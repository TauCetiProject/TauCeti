/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FixedPoints.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.CanonicalMap

/-!
# The canonical map for a fixed subgroup

For each endomorphism, the displacement of two points agrees precisely when their ratio
is fixed by that endomorphism. The displacements therefore separate the cosets
of the common fixed subgroup. The fibre criterion gives injectivity of the canonical map
without a flatness assumption.

## References

* J. S. Milne, *Algebraic Groups*, Cambridge University Press, 2017, §1.h (fixed points).
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §16.3 (canonical map).
-/

public section

open CategoryTheory WithConv

namespace TauCeti.CommHopfAlgCat

universe u v w

variable {R : Type u} [CommRing R]

/-- For any family of endomorphisms of an affine group over a commutative ring, the
canonical map over the coinvariants of the fixed subgroup is injective. For each endomorphism
`F`, the displacement `g ↦ g * (F g)⁻¹` detects whether two points differ by a fixed point. -/
theorem injective_canonicalMap_fixedPointsHopfIdeal {K : _root_.CommHopfAlgCat.{v} R}
    {ι : Type w} (f : ι → (K ⟶ K)) :
    Function.Injective (fixedPointsHopfIdeal f).canonicalMap := by
  let I := fixedPointsHopfIdeal f
  let d (i : ι) : WithConv (K →ₐ[R] K) :=
    toConv (AlgHom.id R K) * (toConv ((f i).hom : K →ₐ[R] K))⁻¹
  have hd (i : ι) (S : CommAlgCat.{v} R) (g : WithConv (K →ₐ[R] S)) :
      toConv (g.ofConv.comp (d i).ofConv) = g * (BialgHom.mapDomain (f i).hom g)⁻¹ := by
    rw [← AlgHom.mapValue_apply]
    unfold d
    rw [map_mul, map_inv, ← BialgHom.mapDomain_toConv, AlgHom.mapValue_apply,
      ofConv_toConv, AlgHom.comp_id, toConv_ofConv]
  have hf (i : ι) (S : CommAlgCat.{v} R) (g h : WithConv (K →ₐ[R] S)) :
      g.ofConv.comp (d i).ofConv = h.ofConv.comp (d i).ofConv ↔
        BialgHom.mapDomain (f i).hom (g⁻¹ * h) = g⁻¹ * h := by
    rw [← toConv_injective.eq_iff, hd, hd, map_mul, map_inv, eq_mul_inv_iff_mul_eq,
      mul_assoc, eq_inv_mul_iff_mul_eq]
  have hr (i : ι) : (d i).ofConv.range ≤ I.coinvariants := by
    apply HopfIdeal.range_le_coinvariants_of_constant_on_cosets
    intro S g h hn
    exact (hf i S g h).mpr
      ((mem_quotientPointsSubgroup_fixedPointsHopfIdeal_iff f S _).mp hn i)
  apply HopfIdeal.canonicalMap_injective_of_fibre_iff (I := I) I.coinvariants.val
  intro S g h
  refine ⟨fun hgh ↦ ?_, fun hn ↦ AlgHom.ext fun x ↦ ?_⟩
  · apply (mem_quotientPointsSubgroup_fixedPointsHopfIdeal_iff f S _).mpr
    intro i
    apply (hf i S g h).mp
    exact AlgHom.ext fun a ↦ AlgHom.congr_fun hgh ⟨_, hr i ((d i).ofConv.mem_range_self a)⟩
  · have he := HopfIdeal.ofConv_mul_apply_of_mem_coinvariants x.property g hn
    rw [mul_inv_cancel_left] at he
    exact he.symm

end TauCeti.CommHopfAlgCat
