/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Simple
public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Stable
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Coefficient
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.LinearAlgebra.Dimension.DivisionRing

/-!
# The centralizer of a division algebra of maximal degree acting on an abelian variety

Let `ι : E →ₐ[ℚ] End0 A` be an action of a division `ℚ`-algebra `E` on an abelian variety `A`
over `ℚ` through endomorphisms up to isogeny, with `dim A ≤ [E : ℚ]`. For a number field `E`
with `[E : ℚ] = dim A` this is an abelian variety of `GL₂(E)`-type.

A nonzero element `x` of `End0 A` commuting with the action is a unit. Clearing denominators, a
nonzero integer multiple of `x` is an integral endomorphism `a ≠ 0`. Its image is a nonzero abelian
subvariety stable under the action, so it is all of `A` by
`AbelianVariety.IsStable.isIso`. Hence `a` is surjective, so it is an isogeny and a unit of
`End0 A`. The commutant of the action is therefore a division algebra. It acts on the tangent
space at the identity, of dimension `dim A`, so its degree over `ℚ` is at most `dim A`. When `E`
is a field it contains the image of `E`, so it is exactly that image: `E` is its own centralizer
in `End0 A`.

For a simple `A` the whole algebra `End0 A` is a division algebra. The same degree count then shows
that every action of a division algebra `E` with `dim A ≤ [E : ℚ]` is an isomorphism onto `End0 A`.

## Main results

* `AbelianVariety.isUnit_of_forall_commute`: a nonzero rational endomorphism commuting with
  the action is invertible.
* `AbelianVariety.centralizer_range_eq_range`: for a field `E`, the centralizer of the image of
  `E` in `End0 A` is that image.
* `AbelianVariety.IsSimple.bijective_of_dim_le`: for a simple `A`, the action is bijective onto
  `End0 A`.

## References

* K. A. Ribet, *Abelian varieties over `ℚ` and modular forms*, Algebra and Topology 1992
  (Taejon), §2, Theorem 2.1 and the first two steps of its proof.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe w

variable {A : AbelianVariety ℚ} {E : Type w}

/-- A division algebra `D` acting on a positive-dimensional `A` through endomorphisms up to
isogeny receives every map from a division algebra `E` with `dim A ≤ [E : ℚ]` bijectively: the
degree of `D` divides `dim A` by its action on the tangent space at the identity. -/
private lemma algHom_bijective_of_dim_le {D : Type*} [DivisionRing E] [Algebra ℚ E]
    [DivisionRing D] [Algebra ℚ D] (φ : E →ₐ[ℚ] D) (j : D →ₐ[ℚ] End0 A) (hA0 : A.dim ≠ 0)
    (hA : A.dim ≤ Module.finrank ℚ E) : Function.Bijective φ := by
  rw [← finrank_tangentSpace_eq_dim] at hA0 hA
  exact φ.bijective_of_finrank_le ((End.tangentSpaceAlgHom A).comp j)
    (Nat.pos_of_ne_zero (by exact_mod_cast hA0)) (by exact_mod_cast hA)

/-- **Nonzero elements of the commutant of a division algebra of maximal degree are units.** Let a
division `ℚ`-algebra `E` act on `A` through `ι` with `dim A ≤ [E : ℚ]`. Every nonzero rational
endomorphism `x` of `A` commuting with the action is a unit of `End0 A`. -/
theorem isUnit_of_forall_commute [DivisionRing E] [Algebra ℚ E] {ι : E →ₐ[ℚ] End0 A}
    (hA : A.dim ≤ Module.finrank ℚ E) {x : End0 A} (hx : ∀ y : E, Commute x (ι y))
    (h0 : x ≠ 0) : IsUnit x := by
  obtain ⟨n, a, hn, ha⟩ :=
    CoefficientHom.exists_zsmul_eq_ofHom ((CoefficientHom.endEquiv ℚ A).symm x)
  replace ha : (1 : ℚ) ⊗ₜ[ℤ] End.ofHom a = (n : ℚ) • x := by
    rw [Int.cast_smul_eq_zsmul]
    exact CoefficientHom.one_tmul_ofHom_eq_zsmul_iff.mpr ha
  have hnx : (n : ℚ) • x ≠ 0 := smul_ne_zero (Int.cast_ne_zero.mpr hn) h0
  -- The image of `a` is a stable abelian subvariety of positive dimension, hence all of `A`.
  have hstable : IsStable (imageι a) ι :=
    isStable_imageι_of_commute fun y ↦ ha ▸ (hx y).smul_left (n : ℚ)
  have hdim : (image a).dim ≠ 0 := fun hz ↦ hnx <| by
    have hq : toImage a = 1 := ((isZero_iff_dim_eq_zero (image a)).mpr hz).eq_of_tgt _ _
    rw [← ha, ← toImage_imageι a, hq, Hom.one_comp, ← End.toHom_zero, End.ofHom_toHom,
      tmul_zero]
  have := hstable.isIso hdim hA
  have : Surjective (Hom.toSchemeHom a) := by
    rw [← toImage_imageι a, Hom.toSchemeHom_comp]
    infer_instance
  -- So `a` is an isogeny, and `x` is a nonzero rational multiple of the unit `1 ⊗ a`.
  have hu := (isIsogeny_of_surjective_of_dim_eq a rfl).isUnit_includeRight_end0
  rw [Algebra.TensorProduct.includeRight_apply, ha] at hu
  exact (isUnit_smul_iff (Units.mk0 (n : ℚ) (Int.cast_ne_zero.mpr hn)) x).mp hu

/-- **A field of maximal degree acting on an abelian variety is its own centralizer.** Let a
field `E` act on `A` through `ι` with `dim A ≤ [E : ℚ]`, as for an abelian variety of
`GL₂(E)`-type. Then the centralizer of the image of `E` in `End0 A` is that image: a rational
endomorphism commutes with the action exactly when it lies in the image of `E`. -/
theorem centralizer_range_eq_range [Field E] [Algebra ℚ E] (ι : E →ₐ[ℚ] End0 A)
    (hA : A.dim ≤ Module.finrank ℚ E) :
    Subalgebra.centralizer ℚ (Set.range ι) = ι.range := by
  let C := Subalgebra.centralizer ℚ (Set.range ι)
  have hC (y : E) : ι y ∈ C := Subalgebra.mem_centralizer_iff ℚ |>.mpr
    fun _ ⟨z, hz⟩ ↦ by rw [← hz, ← map_mul, ← map_mul, mul_comm]
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · rcases subsingleton_or_nontrivial (End0 A) with h | h
    · exact ⟨0, Subsingleton.elim _ _⟩
    -- Every nonzero element of the centralizer is a unit of `End0 A`, with inverse again in the
    -- centralizer, so the centralizer is a division algebra.
    have hunit (c : C) : IsUnit c ∨ c = 0 := by
      refine or_iff_not_imp_right.mpr fun hc ↦ ?_
      have hcomm := (Subalgebra.mem_centralizer_iff ℚ).mp c.property
      obtain ⟨u, hu⟩ := isUnit_of_forall_commute hA (fun y ↦ (hcomm (ι y) ⟨y, rfl⟩).symm)
        (fun h ↦ hc (Subtype.ext h))
      have hinv : (↑u⁻¹ : End0 A) ∈ C := (Subalgebra.mem_centralizer_iff ℚ).mpr
        fun g hg ↦ (Commute.units_inv_right (hu ▸ hcomm g hg)).eq
      refine ⟨⟨c, ⟨_, hinv⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩ <;>
        simp only [MulMemClass.coe_mul, OneMemClass.coe_one, ← hu, Units.mul_inv, Units.inv_mul]
    -- The instance `Subalgebra.toRing` is not found by instance search on `End0 A`.
    let : Ring C := @Subalgebra.toRing ℚ (End0 A) _ _ _ C
    let : DivisionRing C := DivisionRing.ofIsUnitOrEqZero hunit
    have hA0 : A.dim ≠ 0 := fun h0 ↦ not_subsingleton _ (subsingleton_end0_of_dim_eq_zero h0)
    obtain ⟨y, hy⟩ := (algHom_bijective_of_dim_le (ι.codRestrict C hC) C.val hA0 hA).2 ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · rintro _ ⟨y, rfl⟩
    exact hC y

/-- **The endomorphism algebra of a simple abelian variety of `GL₂`-type is the acting field.**
If `A` is simple, then every action `ι` on `A` of a division `ℚ`-algebra `E` with
`dim A ≤ [E : ℚ]` is a bijection onto `End0 A`. -/
theorem IsSimple.bijective_of_dim_le [DivisionRing E] [Algebra ℚ E] (hS : IsSimple A)
    (ι : E →ₐ[ℚ] End0 A) (hA : A.dim ≤ Module.finrank ℚ E) : Function.Bijective ι := by
  have := nontrivial_end0 hS.dim_ne_zero
  let : DivisionRing (End0 A) := hS.divisionRingEnd0
  exact algHom_bijective_of_dim_le ι (AlgHom.id ℚ (End0 A)) hS.dim_ne_zero hA

end TauCeti.AlgebraicGeometry.AbelianVariety
