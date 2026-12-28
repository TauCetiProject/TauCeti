/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Multivector.Poisson.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.LinearAlgebra.Alternating.Basic
import TauCeti.LinearAlgebra.BilinearMap.Multilinear

/-!
# Descent of bivector fields along a map with a section

Let `φ : M → N` be a map that is smooth on an open set `U`, and `π` a bivector field on `M`. The
functions `f ∘ φ` on `U`, for `f` smooth on `N`, have a bracket `π(d(f ∘ φ), d(g ∘ φ))`. If these
brackets are constant on the fibres of `φ` in `U`, and `φ` has a smooth section with values in `U`,
then there is exactly one bivector field `θ` on `N` with

`{f, g}_θ (φ x) = π_x (d(f ∘ φ), d(g ∘ φ))` for `x ∈ U`

(`TauCeti.MultivectorField.existsUnique_poissonBracket_apply_eq_apply_mvfderiv_comp`). When
`φ` maps `U` onto `N` and `π` is Poisson, a bivector field `θ` with this property is Poisson
(`TauCeti.MultivectorField.IsPoisson.of_poissonBracket_apply_eq_apply_mvfderiv_comp`).

This is the local form of the statement that a Poisson structure descends along a surjective
submersion when the brackets of the functions pulled back from the base are pulled back from the
base.

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), Chapter 2 (Poisson maps).
-/

public section

noncomputable section

open Filter Manifold
open scoped ContDiff Topology

namespace TauCeti.MultivectorField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A bivector field `π` takes the differentials at `x` of two functions to the value at `x` of the
bracket of any two smooth functions on `M` with the same germs at `x`. -/
theorem apply_mvfderiv_eq_poissonBracket_apply (π : MultivectorField I M 2)
    {F G : C^∞⟮I, M; ℝ⟯} {f g : M → ℝ} {x : M} (hF : F =ᶠ[𝓝 x] f) (hG : G =ᶠ[𝓝 x] g) :
    π x ![mvfderiv I f x, mvfderiv I g x] = π.poissonBracket F G x := by
  rw [poissonBracket_apply, hF.mvfderiv_eq, hG.mvfderiv_eq]

variable [FiniteDimensional ℝ E] [T2Space M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {φ : M → N} {U : Set M}

/-- The pullback `f ∘ φ` of a smooth function along a map smooth near `x` has the germ at `x` of a
smooth function on `M`. -/
private theorem exists_eventuallyEq_comp (hφ : ContMDiffOn I J ∞ φ U)
    (hU : IsOpen U) {x : M} (hx : x ∈ U) (f : C^∞⟮J, N; ℝ⟯) :
    ∃ F : C^∞⟮I, M; ℝ⟯, F =ᶠ[𝓝 x] f ∘ φ :=
  (f.contMDiff.comp_contMDiffOn hφ).exists_contMDiffMap_eventuallyEq (hU.mem_nhds hx)

/-- The bracket along a section `s` of `φ` of the pullbacks of two functions, as a smooth function
on `N`. -/
private def descentBracket (π : MultivectorField I M 2) (hφ : ContMDiffOn I J ∞ φ U)
    (hU : IsOpen U) {s : N → M} (hs : ContMDiff J I ∞ s) (hsU : ∀ n, s n ∈ U)
    (f g : C^∞⟮J, N; ℝ⟯) : C^∞⟮J, N; ℝ⟯ where
  val n := π (s n) ![mvfderiv I (f ∘ φ) (s n), mvfderiv I (g ∘ φ) (s n)]
  property n := by
    obtain ⟨F, hF⟩ := exists_eventuallyEq_comp hφ hU (hsU n) f
    obtain ⟨G, hG⟩ := exists_eventuallyEq_comp hφ hU (hsU n) g
    refine ((π.poissonBracket F G).contMDiff.comp hs).contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hs.continuous.continuousAt.eventually hF.eventuallyEq_nhds,
      hs.continuous.continuousAt.eventually hG.eventuallyEq_nhds] with k hFk hGk
    exact π.apply_mvfderiv_eq_poissonBracket_apply hFk hGk

private theorem descentBracket_apply (π : MultivectorField I M 2) (hφ : ContMDiffOn I J ∞ φ U)
    (hU : IsOpen U) {s : N → M} (hs : ContMDiff J I ∞ s) (hsU : ∀ n, s n ∈ U)
    (f g : C^∞⟮J, N; ℝ⟯) (n : N) :
    descentBracket π hφ hU hs hsU f g n =
      π (s n) ![mvfderiv I (f ∘ φ) (s n), mvfderiv I (g ∘ φ) (s n)] :=
  (rfl)

/-- The bracket along a section, as a bilinear map. -/
private def descentBilin (π : MultivectorField I M 2) (hφ : ContMDiffOn I J ∞ φ U)
    (hU : IsOpen U) {s : N → M} (hs : ContMDiff J I ∞ s) (hsU : ∀ n, s n ∈ U) :
    C^∞⟮J, N; ℝ⟯ →ₗ[ℝ] C^∞⟮J, N; ℝ⟯ →ₗ[ℝ] C^∞⟮J, N; ℝ⟯ :=
  .mk₂ ℝ (descentBracket π hφ hU hs hsU)
    (fun f f' g ↦ by
      ext n
      obtain ⟨F, hF⟩ := exists_eventuallyEq_comp hφ hU (hsU n) f
      obtain ⟨F', hF'⟩ := exists_eventuallyEq_comp hφ hU (hsU n) f'
      obtain ⟨G, hG⟩ := exists_eventuallyEq_comp hφ hU (hsU n) g
      have h : ⇑(F + F') =ᶠ[𝓝 (s n)] ⇑(f + f') ∘ φ := hF.add hF'
      rw [ContMDiffMap.coe_add, Pi.add_apply, descentBracket_apply, descentBracket_apply,
        descentBracket_apply, π.apply_mvfderiv_eq_poissonBracket_apply hF hG,
        π.apply_mvfderiv_eq_poissonBracket_apply hF' hG,
        π.apply_mvfderiv_eq_poissonBracket_apply h hG, poissonBracket_add_left,
        ContMDiffMap.coe_add, Pi.add_apply])
    (fun c f g ↦ by
      ext n
      obtain ⟨F, hF⟩ := exists_eventuallyEq_comp hφ hU (hsU n) f
      obtain ⟨G, hG⟩ := exists_eventuallyEq_comp hφ hU (hsU n) g
      have h : ⇑(c • F) =ᶠ[𝓝 (s n)] ⇑(c • f) ∘ φ := hF.const_smul c
      rw [ContMDiffMap.coe_smul, Pi.smul_apply, descentBracket_apply, descentBracket_apply,
        π.apply_mvfderiv_eq_poissonBracket_apply hF hG,
        π.apply_mvfderiv_eq_poissonBracket_apply h hG, poissonBracket_smul_left,
        ContMDiffMap.coe_smul, Pi.smul_apply])
    (fun f g g' ↦ by
      ext n
      obtain ⟨F, hF⟩ := exists_eventuallyEq_comp hφ hU (hsU n) f
      obtain ⟨G, hG⟩ := exists_eventuallyEq_comp hφ hU (hsU n) g
      obtain ⟨G', hG'⟩ := exists_eventuallyEq_comp hφ hU (hsU n) g'
      have h : ⇑(G + G') =ᶠ[𝓝 (s n)] ⇑(g + g') ∘ φ := hG.add hG'
      rw [ContMDiffMap.coe_add, Pi.add_apply, descentBracket_apply, descentBracket_apply,
        descentBracket_apply, π.apply_mvfderiv_eq_poissonBracket_apply hF hG,
        π.apply_mvfderiv_eq_poissonBracket_apply hF hG',
        π.apply_mvfderiv_eq_poissonBracket_apply hF h, poissonBracket_add_right,
        ContMDiffMap.coe_add, Pi.add_apply])
    fun c f g ↦ by
      ext n
      obtain ⟨F, hF⟩ := exists_eventuallyEq_comp hφ hU (hsU n) f
      obtain ⟨G, hG⟩ := exists_eventuallyEq_comp hφ hU (hsU n) g
      have h : ⇑(c • G) =ᶠ[𝓝 (s n)] ⇑(c • g) ∘ φ := hG.const_smul c
      rw [ContMDiffMap.coe_smul, Pi.smul_apply, descentBracket_apply, descentBracket_apply,
        π.apply_mvfderiv_eq_poissonBracket_apply hF hG,
        π.apply_mvfderiv_eq_poissonBracket_apply hF h, poissonBracket_smul_right,
        ContMDiffMap.coe_smul, Pi.smul_apply]

/-- The bracket along a section, as an alternating map. -/
private def descentAlternating (π : MultivectorField I M 2) (hφ : ContMDiffOn I J ∞ φ U)
    (hU : IsOpen U) {s : N → M} (hs : ContMDiff J I ∞ s) (hsU : ∀ n, s n ∈ U) :
    C^∞⟮J, N; ℝ⟯ [⋀^Fin 2]→ₗ[ℝ] C^∞⟮J, N; ℝ⟯ :=
  have h : (descentBilin π hφ hU hs hsU).IsAlt := fun f ↦ by
    ext n
    rw [descentBilin, LinearMap.mk₂_apply, descentBracket_apply]
    exact (π (s n)).toAlternatingMap.map_vecCons_self _
  h.toAlternatingMap

private theorem descentAlternating_apply (π : MultivectorField I M 2) (hφ : ContMDiffOn I J ∞ φ U)
    (hU : IsOpen U) {s : N → M} (hs : ContMDiff J I ∞ s) (hsU : ∀ n, s n ∈ U)
    (v : Fin 2 → C^∞⟮J, N; ℝ⟯) :
    descentAlternating π hφ hU hs hsU v = descentBracket π hφ hU hs hsU (v 0) (v 1) :=
  (LinearMap.IsAlt.toAlternatingMap_apply _ v).trans (LinearMap.mk₂_apply ..)

private theorem descentAlternating_mem_multiderivations (π : MultivectorField I M 2)
    (hφ : ContMDiffOn I J ∞ φ U) (hU : IsOpen U) {s : N → M} (hs : ContMDiff J I ∞ s)
    (hsU : ∀ n, s n ∈ U) (hφs : ∀ n, φ (s n) = n) :
    descentAlternating π hφ hU hs hsU ∈
      AlternatingMap.multiderivations ℝ C^∞⟮J, N; ℝ⟯ C^∞⟮J, N; ℝ⟯ (Fin 2) := by
  refine AlternatingMap.mem_multiderivations_of_leibniz 1 fun v a b ↦ ?_
  ext n
  obtain ⟨F, hF⟩ := exists_eventuallyEq_comp hφ hU (hsU n) (v 0)
  obtain ⟨A, hA⟩ := exists_eventuallyEq_comp hφ hU (hsU n) a
  obtain ⟨B, hB⟩ := exists_eventuallyEq_comp hφ hU (hsU n) b
  have h : ⇑(A * B) =ᶠ[𝓝 (s n)] ⇑(a * b) ∘ φ := hA.mul hB
  have hA' : A (s n) = a n := by rw [hA.eq_of_nhds, Function.comp_apply, hφs]
  have hB' : B (s n) = b n := by rw [hB.eq_of_nhds, Function.comp_apply, hφs]
  simp only [descentAlternating_apply, descentBracket_apply, Function.update_self,
    Function.update_of_ne (Fin.zero_ne_one (n := 0)), ContMDiffMap.coe_add, Pi.add_apply,
    smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply]
  rw [π.apply_mvfderiv_eq_poissonBracket_apply hF hA,
    π.apply_mvfderiv_eq_poissonBracket_apply hF hB, ← ContMDiffMap.coe_mul,
    π.apply_mvfderiv_eq_poissonBracket_apply hF h, poissonBracket_mul_right, ← hA', ← hB']
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply]

variable [IsManifold J ∞ N] [FiniteDimensional ℝ E'] [T2Space N]

/-- **Descent of a bivector field.** Let `φ : M → N` be smooth on an open set `U`, with a smooth
section `s` whose values lie in `U`, and let `π` be a bivector field on `M`. If the brackets
`π(d(f ∘ φ), d(g ∘ φ))` of functions pulled back from `N` are constant on the fibres of `φ` in `U`,
then there is exactly one bivector field `θ` on `N` whose bracket pulls back to them on `U`. -/
theorem existsUnique_poissonBracket_apply_eq_apply_mvfderiv_comp [BoundarylessManifold J N]
    (π : MultivectorField I M 2) (hφ : ContMDiffOn I J ∞ φ U) (hU : IsOpen U) {s : N → M}
    (hs : ContMDiff J I ∞ s) (hsU : ∀ n, s n ∈ U) (hφs : ∀ n, φ (s n) = n)
    (hπ : ∀ f g : C^∞⟮J, N; ℝ⟯, ∀ x ∈ U, ∀ y ∈ U, φ x = φ y →
      π x ![mvfderiv I (f ∘ φ) x, mvfderiv I (g ∘ φ) x] =
        π y ![mvfderiv I (f ∘ φ) y, mvfderiv I (g ∘ φ) y]) :
    ∃! θ : MultivectorField J N 2, ∀ f g : C^∞⟮J, N; ℝ⟯, ∀ x ∈ U,
      θ.poissonBracket f g (φ x) = π x ![mvfderiv I (f ∘ φ) x, mvfderiv I (g ∘ φ) x] := by
  refine ⟨(descentAlternating π hφ hU hs hsU).toMultivectorField
    (descentAlternating_mem_multiderivations π hφ hU hs hsU hφs), fun f g x hx ↦ ?_,
    fun θ hθ ↦ eq_of_poissonBracket_eq fun f g ↦ ?_⟩
  · rw [poissonBracket_toMultivectorField, descentAlternating_apply, descentBracket_apply]
    exact hπ f g _ (hsU _) x hx (hφs _)
  · ext n
    rw [poissonBracket_toMultivectorField, descentAlternating_apply, descentBracket_apply]
    simpa only [hφs, Matrix.cons_val_zero, Matrix.cons_val_one] using hθ f g (s n) (hsU n)

/-- **A bivector field descended from a Poisson one is Poisson.** Let `φ : M → N` be smooth on an
open set `U` with `φ(U) = N`, and let `π` be a Poisson bivector field on `M`. A bivector field on
`N` whose bracket pulls back on `U` to the bracket of `π` is Poisson. -/
theorem IsPoisson.of_poissonBracket_apply_eq_apply_mvfderiv_comp {π : MultivectorField I M 2}
    (hπ : π.IsPoisson) (hφ : ContMDiffOn I J ∞ φ U) (hU : IsOpen U)
    (hφU : Set.SurjOn φ U Set.univ) {θ : MultivectorField J N 2}
    (hθ : ∀ f g : C^∞⟮J, N; ℝ⟯, ∀ x ∈ U,
      θ.poissonBracket f g (φ x) = π x ![mvfderiv I (f ∘ φ) x, mvfderiv I (g ∘ φ) x]) :
    θ.IsPoisson := by
  rw [isPoisson_iff_jacobi]
  intro f g h
  ext n
  obtain ⟨x, hx, rfl⟩ := hφU (Set.mem_univ n)
  obtain ⟨F, hF⟩ := exists_eventuallyEq_comp hφ hU hx f
  obtain ⟨G, hG⟩ := exists_eventuallyEq_comp hφ hU hx g
  obtain ⟨K, hK⟩ := exists_eventuallyEq_comp hφ hU hx h
  -- Near `x`, the bracket of the extensions is the pullback of the bracket on `N`.
  have hbr {a b : C^∞⟮J, N; ℝ⟯} {A B : C^∞⟮I, M; ℝ⟯} (hA : A =ᶠ[𝓝 x] a ∘ φ)
      (hB : B =ᶠ[𝓝 x] b ∘ φ) : π.poissonBracket A B =ᶠ[𝓝 x] θ.poissonBracket a b ∘ φ := by
    filter_upwards [hA.eventuallyEq_nhds, hB.eventuallyEq_nhds, hU.mem_nhds hx] with y hAy hBy hy
    rw [Function.comp_apply, hθ a b y hy, π.apply_mvfderiv_eq_poissonBracket_apply hAy hBy]
  have hJ := congr($(hπ.jacobi F G K) x)
  simpa only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_zero, Pi.zero_apply,
    (hbr hF (hbr hG hK)).eq_of_nhds, (hbr hG (hbr hK hF)).eq_of_nhds,
    (hbr hK (hbr hF hG)).eq_of_nhds, Function.comp_apply] using hJ

end TauCeti.MultivectorField
