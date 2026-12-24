/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Norm.Index
public import TauCeti.FieldTheory.Galois.Complex
public import TauCeti.RingTheory.Norm.Archimedean
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.CyclicAutomorphism
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Archimedean multiplicative-group Herbrand quotients

For every finite extension `L` of `ℝ` or `ℂ`, the Herbrand quotient of `Lˣ` with its
Galois action equals the extension degree. Thus a real place which becomes complex
contributes `2`, whereas an unchanged real place or a complex place contributes `1`.
These are the archimedean factors in the Herbrand quotient calculation for `S`-ideles.

The real calculation uses Mathlib's `Real.nonempty_algEquiv_or`: an algebraic extension
of `ℝ` is isomorphic to `ℝ` or `ℂ`. For `ℂ/ℝ` the norm group consists of the positive
units, whose subgroup has index two (`Units.index_posSubgroup`). Hilbert 90
and cyclic two-periodicity identify each Herbrand quotient with this norm index.

The same holds over any field `F` isomorphic to `ℝ`
(`TauCeti.herbrandQuotient_units_eq_finrank_of_ringEquiv`), such as the completion of a number
field at a real place: through the isomorphism a finite extension of `F` becomes an `ℝ`-algebra
with the same automorphisms.

Hilbert 90 for `ℂ/ℝ` also gives the vanishing of `H²` for a real torus whose cocharacter lattice
`Y` has a basis that `-σ` permutes by an involution `τ`
(`AddEquiv.isZero_groupCohomology_cyclicRep_of_apply_eq_inv_conj_of_even`). In these coordinates
`σ ⊗ conj` acts on `Y ⊗ ℂˣ = ι → ℂˣ` by `f ↦ (i ↦ (conj (f (τ i)))⁻¹)`. A fixed coordinate is a
norm-one circle, and an exchanged pair of coordinates is `Res_(ℂ/ℝ) G_m`.

## References

* J. S. Milne, *Class Field Theory*, Chapter VII, Proposition 2.7, the local factors
  of the `S`-idele Herbrand quotient: https://www.jmilne.org/math/CourseNotes/CFT.pdf
* R. E. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986),
  Lemmas 10.2–10.4 (the vanishing of `H²` for fundamental real tori).
-/

public noncomputable section

namespace TauCeti

/-- The multiplicative group of any finite real extension has Herbrand quotient equal to
its degree, including the contribution `2` when a real place becomes complex. -/
@[simp]
theorem herbrandQuotient_units_eq_finrank_real (L : Type) [Field L] [Algebra ℝ L]
    [FiniteDimensional ℝ L] :
    TateCohomology.herbrandQuotient (Rep.ofMulDistribMulAction (L ≃ₐ[ℝ] L) Lˣ) =
      Module.finrank ℝ L := by
  rcases Real.nonempty_algEquiv_or L with h | h
  · obtain ⟨e⟩ := h
    have : IsGalois ℝ L := IsGalois.of_algEquiv e.symm
    have : IsCyclic (L ≃ₐ[ℝ] L) :=
      isCyclic_of_injective e.autCongr.toMonoidHom e.autCongr.injective
    rw [herbrandQuotient_units_eq_index_normGroup, index_normGroup_real]
  · obtain ⟨e⟩ := h
    have : IsGalois ℝ L := IsGalois.of_algEquiv e.symm
    have : IsCyclic (L ≃ₐ[ℝ] L) :=
      isCyclic_of_injective e.autCongr.toMonoidHom e.autCongr.injective
    rw [herbrandQuotient_units_eq_index_normGroup, index_normGroup_real]

/-- The multiplicative group of any finite extension `L` of a field `F` isomorphic to `ℝ` has
Herbrand quotient equal to its degree. This applies to the completion of a number field at a
real place, which is isomorphic to `ℝ` without being an `ℝ`-algebra. -/
theorem herbrandQuotient_units_eq_finrank_of_ringEquiv {F : Type} [Field F] (φ : ℝ ≃+* F)
    (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L] :
    TateCohomology.herbrandQuotient (Rep.ofMulDistribMulAction (L ≃ₐ[F] L) Lˣ) =
      Module.finrank F L := by
  -- make `L` an `ℝ`-algebra through `φ`; its `ℝ`- and `F`-automorphisms are then the same
  let : Algebra ℝ F := φ.toRingHom.toAlgebra
  let : Algebra ℝ L := ((algebraMap F L).comp φ.toRingHom).toAlgebra
  have : IsScalarTower ℝ F L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hrank : Module.finrank ℝ L = Module.finrank F L :=
    Algebra.finrank_eq_of_equiv_equiv φ (RingEquiv.refl L) rfl
  have : FiniteDimensional ℝ L := Module.finite_of_finrank_pos (hrank ▸ Module.finrank_pos)
  have hsurj : Function.Surjective
      (AlgEquiv.restrictScalarsHom ℝ : (L ≃ₐ[F] L) →* (L ≃ₐ[ℝ] L)) := fun ψ ↦ by
    refine ⟨AlgEquiv.ofCommutes (e := ψ.toRingEquiv) fun a ↦ ?_, AlgEquiv.ext fun _ ↦ rfl⟩
    obtain ⟨r, rfl⟩ := φ.surjective a
    exact ψ.commutes r
  rw [← hrank, ← herbrandQuotient_units_eq_finrank_real L,
    ← TateCohomology.herbrandQuotient_res_of_bijective
      ⟨AlgEquiv.restrictScalarsHom_injective ℝ, hsurj⟩]
  -- `restrictScalars` does not change the underlying map, so restricting the action of the
  -- `ℝ`-automorphisms on `Lˣ` along it is the action of the `F`-automorphisms
  rfl

end TauCeti

namespace AddEquiv

/-- **`H² = 0` for a real torus with sign and exchanged-pair blocks.** Let `τ` be a map of `ι`,
and let `A` be an automorphism of `ι → ℂˣ` with `A^[2] = id` and `A f i = (conj (f (τ i)))⁻¹`;
then `τ` is an involution. The cyclic representation of `C₂` given by `A` has zero cohomology in
every positive even degree. -/
theorem isZero_groupCohomology_cyclicRep_of_apply_eq_inv_conj_of_even {ι : Type}
    (A : (ι → Additive ℂˣ) ≃+ (ι → Additive ℂˣ)) (hA : (⇑A)^[2] = id) (τ : ι → ι)
    (hAc : ∀ f j, A f j = .ofMul (Units.map (starRingEnd ℂ : ℂ →* ℂ) (f (τ j)).toMul)⁻¹)
    (i : ℕ) [NeZero i] (hi : Even i) :
    CategoryTheory.Limits.IsZero (groupCohomology (A.cyclicRep hA) i) := by
  refine isZero_groupCohomology_cyclicRep_of_apply_eq_of_even A hA
    (-MonoidHom.toAdditive (Units.map (starRingEnd ℂ : ℂ →* ℂ))) τ (fun f j ↦ by simp [hAc])
    (fun _ _ x hx ↦ ?_) i hi
  -- a fixed point `x` has `x · conj x = 1`, so it is `y / conj y` by Hilbert 90
  have h1 : (x.toMul : ℂ) * starRingEnd ℂ x.toMul = 1 := by
    have := congrArg (fun z : Additive ℂˣ ↦ ((z.toMul : ℂˣ) : ℂ)) hx
    simp only [_root_.neg_apply, MonoidHom.toAdditive_apply_apply, toMul_neg, toMul_ofMul,
      Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_ofClass] at this
    calc (x.toMul : ℂ) * starRingEnd ℂ x.toMul
        = (starRingEnd ℂ x.toMul)⁻¹ * starRingEnd ℂ x.toMul := by rw [this]
      _ = 1 := inv_mul_cancel₀ (by simp)
  have hn : Algebra.norm ℝ (x.toMul : ℂ) = 1 := by
    rw [Algebra.norm_complex_apply]
    exact_mod_cast (Complex.mul_conj _).symm.trans h1
  obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one
    ((Subgroup.eq_top_iff' _).mp TauCeti.zpowers_conjAe_eq_top) hn
  refine ⟨Additive.ofMul y, Additive.toMul.injective (Units.ext ?_)⟩
  simpa [div_eq_mul_inv] using hy

end AddEquiv
