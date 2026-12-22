/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Support
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.AdelicIwasawa
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.Support
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.UnipotentInvariance
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.WeakApproximation

/-!
# Constancy of automorphic functions on a unitary group with a hyperbolic plane

Let `E` be a CM field that contains a primitive fourth and a primitive seventh root of unity. Let
`V` and `V₀` be hermitian spaces with adelic frames (`TauCeti.FramedHermitianSpace`), and `D` a
rational isotropic splitting of `V` over `V₀` along one hyperbolic plane. Let `S` be a nonempty set
of finite places stable under conjugation, and `f` a continuous function on the adelic unitary group
`G(V)`, left invariant under the rational points `Γ_V`
(`TauCeti.FramedHermitianSpace.IsAutomorphicFunction`). Suppose that `f` is right invariant under
the finite points supported on `S` and under the elements of `K₀` trivial on `S`, and that its
values `f(m(t, g₀))` on the adelic Levi elements of `D` do not depend on the torus part `t ∈
GL_1(𝔸)`. Then `f` is constant (`TauCeti.IsotropicSplitting.apply_eq_apply_one`).

This is a substitute for strong approximation in the special unitary group with respect to the
places of `S`, which need not include an archimedean one. That theorem would show that `f` depends
only on the determinant; here the torus hypothesis takes care of the determinant, and the proof
uses additive strong approximation, Witt's theorem, weak approximation and the adelic Iwasawa
decomposition. The roots of unity are used only for the Iwasawa decomposition.

## Method

Left translation by the adelic unipotent elements of `D` and of `D.swap` fixes `f`, by additive
strong approximation (`TauCeti.IsotropicSplitting.apply_adelicUnipotent_mul_eq`).

* *Levi elements.* Let `R` be a finite set of finite places stable under conjugation. By Witt's
  theorem every rational point `γ` of `U(V₀)` has a Levi lift whose cut along `R` fixes `f`. The
  torus part does not matter, so `f` has the value `f 1` at the cut of `m(t, γ)` for every `t`. By
  weak approximation in `U(V₀)` the same holds for `m(t, g₀)` with `g₀` any adelic point.
* *Finite points.* Let `k ∈ G_f`, and let `R` contain the places where `k` is not integral. By the
  Iwasawa decomposition `(1, k) κ` is a unipotent element times a Levi element, for some `κ` in the
  standard compact subgroup. Its cut along `R` differs from `(1, k)` by an element of `K₀`, and
  right translation by `K₀` fixes `f`. So `f (1, k) = f 1`.
* *All points.* The products `γ (1, k)`, with `γ` rational and `k ∈ G_f`, are dense in `G(V)` by
  weak approximation at the infinite places.

## Main results

* `TauCeti.IsotropicSplitting.apply_cut_adelicLevi_eq_apply_one`: `f` has the value `f 1` at the
  cuts of adelic Levi elements along finitely many places.
* `TauCeti.IsotropicSplitting.apply_eq_apply_one`: `f` is constant.

## References

* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Academic Press (1994),
  Chapter 7, for strong and weak approximation.

## Attribution

Adapted from `New.Exchange.IsAutFunction.apply_closurePart_levi_eq_apply_one` and
`New.Exchange.IsAutFunction.apply_eq_apply_one` in
`src/Lib/SiegelWeil/Formula/StrongApproximation.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There `f` is complex valued and the invariance
under unipotent elements is used for all splittings of `V` over `V₀`; here only `D` and `D.swap`
are used, and `f` has values in any Hausdorff space.
-/

public section

noncomputable section

open Matrix NumberField NumberField.IsCMField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] {s : n → ℤˣ}
  {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram Unit)
  {S : Set (HeightOneSpectrum (𝓞 E))} (hS : conjPlace ⁻¹' S = S) (hSne : S.Nonempty)
  {X : Type*} [TopologicalSpace X] [T2Space X] {f : adelicUnitaryGroup E s → X}
  (hf : V.IsAutomorphicFunction f)
  (hfS : ∀ h ∈ finiteAdelicUnitaryGroup.supportedOn E n S, ∀ g,
    f (g * adelicUnitaryGroup.ofFinite E s h) = f g)
  (hft : ∀ (t : GL Unit (InfiniteAdeleRing E) × GL Unit 𝔸ᶠ[E]) (g₀ : adelicUnitaryGroup E s₀),
    f (D.adelicLevi (t, g₀)) = f (D.adelicLevi (1, g₀)))

include hS hSne hf hfS hft

/-- **Values at cut Levi elements.** Let `f` be automorphic for `V`, right invariant under the
finite points supported on a nonempty conjugation-stable set `S` of places, and independent of the
torus part `t` at the adelic Levi elements `m(t, g₀)` of a splitting `D` of a hyperbolic plane off
`V`. Then `f` has the value `f 1` at the cut of every adelic Levi element along every finite
conjugation-stable set `R` of finite places. -/
theorem apply_cut_adelicLevi_eq_apply_one {R : Set (HeightOneSpectrum (𝓞 E))}
    (hR : conjPlace ⁻¹' R = R) (hRfin : R.Finite)
    (x : (GL Unit (InfiniteAdeleRing E) × GL Unit 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    f (adelicUnitaryGroup.cut E s R hR (D.adelicLevi x)) = f 1 := by
  -- The cut of a Levi element is a Levi element, and its torus part does not matter.
  have h_drop (t : GL Unit (InfiniteAdeleRing E) × GL Unit 𝔸ᶠ[E]) (g₀ : adelicUnitaryGroup E s₀) :
      f (adelicUnitaryGroup.cut E s R hR (D.adelicLevi (t, g₀))) =
        f (D.adelicLevi (1, adelicUnitaryGroup.cut E s₀ R hR g₀)) := by
    rw [cut_adelicLevi, hft]
  have h_closure : conjClosure hRfin.toFinset = R := by
    rw [conjClosure, hRfin.coe_toFinset, hR, Set.union_self]
  obtain ⟨t, g₀⟩ := x
  rw [h_drop]
  -- By weak approximation in `U(V₀)` it is enough to treat `g₀ = γ (1, h)`, with `γ` rational and
  -- `h` trivial on `R`.
  have h_cont : Continuous fun g₀ ↦
      f (D.adelicLevi (1, adelicUnitaryGroup.cut E s₀ R hR g₀)) :=
    hf.continuous.comp (D.continuous_adelicLevi.comp
      (continuous_const.prodMk (adelicUnitaryGroup.continuous_cut s₀ hR)))
  refine congrFun ((V₀.denseRange_mul_ofFinite hRfin.toFinset).equalizer h_cont continuous_const
    (funext fun ⟨⟨γ, hγ⟩, h, hh⟩ ↦ ?_)) g₀
  rw [V₀.rationalPoints_def] at hγ
  obtain ⟨γ, rfl⟩ := hγ
  have h_cut : finiteAdelicUnitaryGroup.cut E n₀ R hR h = 1 := by
    rwa [← MonoidHom.mem_ker, finiteAdelicUnitaryGroup.ker_cut, ← h_closure]
  -- Some Levi lift of `γ` has a cut that fixes `f`.
  obtain ⟨a, ha⟩ := D.exists_forall_apply_cut_rationalEmbedding_levi_mul_eq_of_supportedOn hS hSne
    hf.continuous (fun _ hγ ↦ hf.rationalPoint_mul hγ) hfS γ
  have ha := ha R hR 1
  rw [mul_one, ← adelicLevi_eq_rationalEmbedding, h_drop] at ha
  simpa only [Function.comp_apply, map_mul, adelicUnitaryGroup.cut_apply s₀ hR
    (adelicUnitaryGroup.ofFinite E s₀ h), adelicUnitaryGroup.finitePart_ofFinite, h_cut, map_one,
    mul_one] using ha

variable (hfK : ∀ k ∈ integralAdelicUnitaryGroup E n ⊓
  finiteAdelicUnitaryGroup.supportedOn E n Sᶜ, ∀ g,
    f (g * adelicUnitaryGroup.ofFinite E s k) = f g)

include hfK

/-- **Automorphic functions on a unitary group with a hyperbolic plane are constant** under level
and torus hypotheses. Let the CM field `E` contain a primitive fourth and a primitive seventh root
of unity, and let `D` split a hyperbolic plane off `V` with complement `V₀`. Let `f` be automorphic
for `V`, and right invariant under the finite points supported on a nonempty conjugation-stable set
`S` of places and under the elements of `K₀` trivial on `S`. If the values of `f` at the adelic
Levi elements `m(t, g₀)` do not depend on `t ∈ GL_1(𝔸)`, then `f` is constant.

The torus hypothesis is needed because `f` could be a function of the determinant. To prove it one
may use that `f` is left invariant under the adelic unipotent elements of `D`, which follows from
the other hypotheses by `apply_adelicUnipotent_mul_eq`. -/
theorem apply_eq_apply_one {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (g : adelicUnitaryGroup E s) : f g = f 1 := by
  -- The unipotent elements are written with a purely imaginary unit, which every CM field has.
  obtain ⟨z, hz⟩ := TauCeti.NumberField.IsCMField.exists_star_ne_self E
  obtain ⟨j, hj⟩ : ∃ j : Eˣ, star (j : E) = -j :=
    ⟨Units.mk0 (z - star z) (sub_ne_zero.mpr hz.symm), by simp⟩
  -- The two level hypotheses together: right translation by `K₀` fixes `f`.
  have h_int (u) (hu : u ∈ integralAdelicUnitaryGroup E n) (y : adelicUnitaryGroup E s) :
      f (y * adelicUnitaryGroup.ofFinite E s u) = f y := by
    rw [← finiteAdelicUnitaryGroup.cut_compl_mul_cut hS u, map_mul, ← mul_assoc,
      hfS _ (finiteAdelicUnitaryGroup.cut_mem_supportedOn hS u),
      hfK _ ⟨finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup _ hu,
        finiteAdelicUnitaryGroup.cut_mem_supportedOn _ u⟩]
  -- The value at a finite point `k`.
  have h_fin (k : finiteAdelicUnitaryGroup E n) : f (adelicUnitaryGroup.ofFinite E s k) = f 1 := by
    obtain ⟨κ, hκ, b, -, -, c, z, g₀, h_iw⟩ :=
      D.exists_mem_maxCompact_mul_eq_adelicUnipotent_mul_adelicLevi h₄ h₇ hj (fun _ ↦ (0 : ℕ))
        (adelicUnitaryGroup.ofFinite E s k)
    -- `k` is integral outside the finite set `T`.
    have hfinite := Filter.eventually_cofinite.1
      (finiteAdelicUnitaryGroup.eventually_proj_mem_range k)
    let T := hfinite.toFinset
    have hT := preimage_conjPlace_conjClosure T
    have hTc : conjPlace ⁻¹' (conjClosure T)ᶜ = (conjClosure T)ᶜ := by rw [Set.preimage_compl, hT]
    -- `(1, k)` is the cut of `(1, k) κ` along `T ∪ conj T` times an integral element `u`.
    let u := (finiteAdelicUnitaryGroup.cut E n (conjClosure T) hT
        (adelicUnitaryGroup.finitePart E s κ))⁻¹ *
      finiteAdelicUnitaryGroup.cut E n (conjClosure T)ᶜ hTc k
    have hu : u ∈ integralAdelicUnitaryGroup E n := by
      refine mul_mem (inv_mem (finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup hT
        ((adelicUnitaryGroup.mem_maxCompact_iff κ).1 hκ).2))
        ((finiteAdelicUnitaryGroup.cut_mem_integralAdelicUnitaryGroup_iff_forall_mem_range
          hTc).2 fun w hw ↦ ?_)
      by_contra h
      exact hw (Or.inl (hfinite.mem_toFinset.2 h))
    have hk : adelicUnitaryGroup.ofFinite E s k =
        adelicUnitaryGroup.cut E s (conjClosure T) hT (adelicUnitaryGroup.ofFinite E s k * κ) *
          adelicUnitaryGroup.ofFinite E s u := by
      rw [adelicUnitaryGroup.cut_apply, map_mul (adelicUnitaryGroup.finitePart E s),
        adelicUnitaryGroup.finitePart_ofFinite, ← map_mul (adelicUnitaryGroup.ofFinite E s),
        map_mul (finiteAdelicUnitaryGroup.cut E n _ hT), mul_assoc, mul_inv_cancel_left,
        finiteAdelicUnitaryGroup.cut_mul_cut_compl]
    -- The cut of the unipotent factor is again unipotent, so it fixes `f`.
    rw [hk, h_int u hu, h_iw, map_mul, cut_adelicUnipotent,
      D.apply_adelicUnipotent_mul_eq hj hS hSne hf.continuous
        (fun _ hγ ↦ hf.rationalPoint_mul hγ) hfS,
      D.apply_cut_adelicLevi_eq_apply_one hS hSne hf hfS hft hT (finite_conjClosure T)]
  -- The products of a rational point and a finite point are dense.
  exact congrFun ((V.denseRange_mul_ofFinite ∅).equalizer hf.continuous continuous_const
    (funext fun ⟨γ, h⟩ ↦ (hf.rationalPoint_mul γ.property _).trans (h_fin h))) g

end IsotropicSplitting

end TauCeti
