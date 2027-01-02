/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Multivector.Schouten
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Multivector.Related

/-!
# Descent of bivector fields along a map with local sections

Let `φ : M → N` be a map that is smooth on an open set `U`, and `π` a bivector field on `M`. The
functions `f ∘ φ` on `U`, for `f` smooth on `N`, have a bracket `π(d(f ∘ φ), d(g ∘ φ))`. If these
brackets are constant on the fibres of `φ` in `U`, and `φ` has a smooth section with values in `U`
near every point of `N`, then there is exactly one bivector field `θ` on `N` with

`{f, g}_θ (φ x) = π_x (d(f ∘ φ), d(g ∘ φ))` for `x ∈ U`

(`TauCeti.MultivectorField.existsUnique_poissonBracket_apply_eq_apply_mvfderiv_comp`). Its value at
`φ x` is the pushforward of `π_x` along `dφ_x`. When `φ` maps `U` onto `N` and `π` is Poisson, a
bivector field `θ` with this property is Poisson
(`TauCeti.MultivectorField.IsPoisson.of_poissonBracket_apply_eq_apply_mvfderiv_comp`).

In particular this applies to one coordinate `y` of a chart `(a, y)`
(`TauCeti.MultivectorField.IsPoisson.exists_apply_snd_eq_apply_mvfderiv_comp`).

This is the statement that a Poisson structure descends along a surjective submersion when the
brackets of the functions pulled back from the base are pulled back from the base.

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
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {φ : M → N} {U : Set M}

/-- The pushforward of `π_x` along `dφ_x`, on the differentials of two functions. -/
private theorem compContinuousLinearMap_precomp_mfderiv_apply [IsManifold I 1 M]
    (π : MultivectorField I M 2) {x : M} (hφ : MDifferentiableAt I J φ x) (f g : C^∞⟮J, N; ℝ⟯) :
    (π x).compContinuousLinearMap (ContinuousLinearMap.precomp ℝ (mfderiv I J φ x))
        ![mvfderiv J f (φ x), mvfderiv J g (φ x)] =
      π x ![mvfderiv I (f ∘ φ) x, mvfderiv I (g ∘ φ) x] := by
  rw [mvfderiv_comp x (f.contMDiff.mdifferentiableAt (by simp)) hφ,
    mvfderiv_comp x (g.contMDiff.mdifferentiableAt (by simp)) hφ]
  exact congrArg (π x) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

variable [IsManifold J ∞ N] [FiniteDimensional ℝ E'] [T2Space N]

/-- Two bivectors at `n` that agree on the differentials of smooth functions are equal. -/
private theorem ext_mvfderiv {n : N} {P P' : (TangentSpace J n →L[ℝ] ℝ) [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ f g : C^∞⟮J, N; ℝ⟯, P ![mvfderiv J f n, mvfderiv J g n] =
      P' ![mvfderiv J f n, mvfderiv J g n]) : P = P' := by
  ext α
  obtain ⟨f, -, hf⟩ := exists_contMDiffMap_mvfderiv_eq (I := J) n (0 : ℝ) (α 0)
  obtain ⟨g, -, hg⟩ := exists_contMDiffMap_mvfderiv_eq (I := J) n (0 : ℝ) (α 1)
  have hα : α = ![mvfderiv J f n, mvfderiv J g n] :=
    funext (Fin.forall_fin_two.2 ⟨hf.symm, hg.symm⟩)
  rw [hα, h]

/-- **Descent of a bivector field.** Let `φ : M → N` be smooth on an open set `U`, with a smooth
section with values in `U` near every point of `N`, and let `π` be a bivector field on `M`. If the
brackets `π(d(f ∘ φ), d(g ∘ φ))` of functions pulled back from `N` are constant on the fibres of `φ`
in `U`, then there is exactly one bivector field `θ` on `N` whose bracket pulls back to them on
`U`. -/
theorem existsUnique_poissonBracket_apply_eq_apply_mvfderiv_comp [IsManifold I 1 M]
    (π : MultivectorField I M 2) (hφ : ContMDiffOn I J ∞ φ U) (hU : IsOpen U)
    (hs : ∀ n, ∃ s : N → M, ContMDiffAt J I ∞ s n ∧ ∀ᶠ m in 𝓝 n, s m ∈ U ∧ φ (s m) = m)
    (hπ : ∀ f g : C^∞⟮J, N; ℝ⟯, ∀ x ∈ U, ∀ y ∈ U, φ x = φ y →
      π x ![mvfderiv I (f ∘ φ) x, mvfderiv I (g ∘ φ) x] =
        π y ![mvfderiv I (f ∘ φ) y, mvfderiv I (g ∘ φ) y]) :
    ∃! θ : MultivectorField J N 2, ∀ f g : C^∞⟮J, N; ℝ⟯, ∀ x ∈ U,
      θ.poissonBracket f g (φ x) = π x ![mvfderiv I (f ∘ φ) x, mvfderiv I (g ∘ φ) x] := by
  have hφU {x : M} (hx : x ∈ U) : ContMDiffAt I J ∞ φ x := hφ.contMDiffAt (hU.mem_nhds hx)
  have hpush {x : M} (hx : x ∈ U) :=
    π.compContinuousLinearMap_precomp_mfderiv_apply ((hφU hx).mdifferentiableAt (by simp))
  have hsurj (n : N) : ∃ x ∈ U, φ x = n := by
    obtain ⟨s, -, hs⟩ := hs n
    exact ⟨s n, hs.self_of_nhds⟩
  -- The value at `n` is the pushforward from any point of `U` over `n`.
  have hval (n : N) : ∃ P : (TangentSpace J n →L[ℝ] ℝ) [⋀^Fin 2]→L[ℝ] ℝ,
      ∀ f g : C^∞⟮J, N; ℝ⟯, ∀ x ∈ U, φ x = n → P ![mvfderiv J f n, mvfderiv J g n] =
        π x ![mvfderiv I (f ∘ φ) x, mvfderiv I (g ∘ φ) x] := by
    obtain ⟨y, hy, rfl⟩ := hsurj n
    exact ⟨_, fun f g x hx hxy ↦ (hpush hy f g).trans (hπ f g y hy x hx hxy.symm)⟩
  choose P hP using hval
  have hPφ {x : M} (hx : x ∈ U) : P (φ x) =
      (π x).compContinuousLinearMap (ContinuousLinearMap.precomp ℝ (mfderiv I J φ x)) :=
    ext_mvfderiv fun f g ↦ (hP _ f g x hx rfl).trans (hpush hx f g).symm
  let θ : MultivectorField J N 2 :=
    { toFun := P
      contMDiff_toFun := fun n ↦ by
        obtain ⟨s, hs, hsU⟩ := hs n
        refine (π.contMDiffAt_pushforward (f := fun _ ↦ φ)
          ((hφU hsU.self_of_nhds.1).comp (n, s n) contMDiffAt_snd) hs).congr_of_eventuallyEq ?_
        filter_upwards [hsU] with m hm
        exact (congrArg (fun k ↦ Bundle.TotalSpace.mk' _ k (P k)) hm.2.symm).trans
          (congrArg (Bundle.TotalSpace.mk' _ (φ (s m))) (hPφ hm.1)) }
  refine ⟨θ, fun f g x hx ↦ (θ.poissonBracket_apply f g _).trans (hP _ f g x hx rfl),
    fun θ' hθ' ↦ ContMDiffSection.ext fun n ↦ ext_mvfderiv fun f g ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := hsurj n
  rw [← poissonBracket_apply, hθ' f g x hx]
  exact (hP _ f g x hx rfl).symm

/-- **A bivector field descended from a Poisson one is Poisson.** Let `φ : M → N` be smooth on an
open set `U` with `φ(U) = N`, and let `π` be a Poisson bivector field on `M`. A bivector field on
`N` whose bracket pulls back on `U` to the bracket of `π` is Poisson. -/
theorem IsPoisson.of_poissonBracket_apply_eq_apply_mvfderiv_comp [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] [T2Space M] {π : MultivectorField I M 2}
    (hπ : π.IsPoisson) (hφ : ContMDiffOn I J ∞ φ U) (hU : IsOpen U)
    (hφU : Set.SurjOn φ U Set.univ) {θ : MultivectorField J N 2}
    (hθ : ∀ f g : C^∞⟮J, N; ℝ⟯, ∀ x ∈ U,
      θ.poissonBracket f g (φ x) = π x ![mvfderiv I (f ∘ φ) x, mvfderiv I (g ∘ φ) x]) :
    θ.IsPoisson := by
  rw [isPoisson_iff_jacobi]
  intro f g h
  ext n
  obtain ⟨x, hx, rfl⟩ := hφU (Set.mem_univ n)
  obtain ⟨F, hF⟩ := hφ.exists_contMDiffMap_eventuallyEq_comp (hU.mem_nhds hx) f
  obtain ⟨G, hG⟩ := hφ.exists_contMDiffMap_eventuallyEq_comp (hU.mem_nhds hx) g
  obtain ⟨K, hK⟩ := hφ.exists_contMDiffMap_eventuallyEq_comp (hU.mem_nhds hx) h
  -- Near `x`, the bracket of the extensions is the pullback of the bracket on `N`.
  have hbr {a b : C^∞⟮J, N; ℝ⟯} {A B : C^∞⟮I, M; ℝ⟯} (hA : A =ᶠ[𝓝 x] a ∘ φ)
      (hB : B =ᶠ[𝓝 x] b ∘ φ) : π.poissonBracket A B =ᶠ[𝓝 x] θ.poissonBracket a b ∘ φ := by
    filter_upwards [hA.eventuallyEq_nhds, hB.eventuallyEq_nhds, hU.mem_nhds hx] with y hAy hBy hy
    rw [Function.comp_apply, hθ a b y hy, π.apply_mvfderiv_eq_poissonBracket_apply hAy hBy]
  have hJ := congr($(hπ.jacobi F G K) x)
  simpa only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.coe_zero, Pi.zero_apply,
    (hbr hF (hbr hG hK)).eq_of_nhds, (hbr hG (hbr hK hF)).eq_of_nhds,
    (hbr hK (hbr hF hG)).eq_of_nhds, Function.comp_apply] using hJ

/-- **Descent to a coordinate of a partial diffeomorphism.** Let `Φ = (a, y)` be a partial
diffeomorphism from `M` to a product `V × F` of normed spaces, such that `y` takes every value in
`F`, and let `π` be a Poisson bivector field on `M`. If the brackets of functions of `y` are
functions of `y`, they are the brackets of a Poisson bivector field `θ` on `F`. The conclusion is
stated for the values of `θ` on covectors, which are brackets of linear functions. -/
theorem IsPoisson.exists_apply_snd_eq_apply_mvfderiv_comp [IsManifold I ∞ M]
    [FiniteDimensional ℝ E] [T2Space M] {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {π : MultivectorField I M 2}
    (hπ : π.IsPoisson) (Φ : PartialDiffeomorph I 𝓘(ℝ, V × F) M (V × F) ∞)
    (hΦ : Set.SurjOn (fun z ↦ (Φ z).2) Φ.source Set.univ)
    (h : ∀ f g : C^∞⟮𝓘(ℝ, F), F; ℝ⟯, ∀ x ∈ Φ.source, ∀ y ∈ Φ.source, (Φ x).2 = (Φ y).2 →
      π x ![mvfderiv I (f ∘ fun z ↦ (Φ z).2) x, mvfderiv I (g ∘ fun z ↦ (Φ z).2) x] =
        π y ![mvfderiv I (f ∘ fun z ↦ (Φ z).2) y, mvfderiv I (g ∘ fun z ↦ (Φ z).2) y]) :
    ∃ θ : MultivectorField 𝓘(ℝ, F) F 2, θ.IsPoisson ∧
      ∀ α β : F →L[ℝ] ℝ, ∀ x ∈ Φ.source, θ (Φ x).2 ![α, β] =
        π x ![mvfderiv I (α ∘ fun z ↦ (Φ z).2) x, mvfderiv I (β ∘ fun z ↦ (Φ z).2) x] := by
  have hsnd : ContMDiffOn I 𝓘(ℝ, F) ∞ (fun z ↦ (Φ z).2) Φ.source :=
    ((contMDiffOn_prod_module_iff _).1 Φ.contMDiffOn).2
  -- The sections `w ↦ Φ⁻¹(a, w)`, with `a` constant, are defined near every point of `F`.
  obtain ⟨θ, hθ, -⟩ := π.existsUnique_poissonBracket_apply_eq_apply_mvfderiv_comp hsnd Φ.open_source
    (fun w ↦ by
      obtain ⟨x, hx, rfl⟩ := hΦ (Set.mem_univ w)
      have hc : Continuous fun w : F ↦ ((Φ x).1, w) := by fun_prop
      have hmem : ((Φ x).1, (Φ x).2) ∈ Φ.target := Φ.map_source hx
      refine ⟨fun w ↦ Φ.symm ((Φ x).1, w), ((Φ.symm.contMDiffOn.contMDiffAt
        (Φ.open_target.mem_nhds hmem)).comp (Φ x).2
          (contMDiff_const.prodMk_space contMDiff_id).contMDiffAt), ?_⟩
      filter_upwards [hc.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds hmem)] with w hw
      exact ⟨Φ.map_target hw, congrArg Prod.snd (Φ.right_inv hw)⟩) h
  refine ⟨θ, hπ.of_poissonBracket_apply_eq_apply_mvfderiv_comp hsnd Φ.open_source hΦ hθ,
    fun α β x hx ↦ ?_⟩
  -- A covector of `F` is the differential of the linear function it defines.
  have hd (γ : F →L[ℝ] ℝ) :
      mvfderiv 𝓘(ℝ, F) (.ofContDiff γ γ.contDiff : C^∞⟮𝓘(ℝ, F), F; ℝ⟯) (Φ x).2 = γ :=
    ContinuousLinearMap.ext fun u ↦ (mvfderiv_eq_fderiv_apply _ _ u).trans (by
      rw [ContMDiffMap.coe_ofContDiff, ContinuousLinearMap.fderiv]
      -- `u` is a tangent vector of `F` on both sides, read on the model space.
      rfl)
  have h := hθ (.ofContDiff α α.contDiff) (.ofContDiff β β.contDiff) x hx
  rwa [poissonBracket_apply, hd, hd, ContMDiffMap.coe_ofContDiff, ContMDiffMap.coe_ofContDiff] at h

end TauCeti.MultivectorField
