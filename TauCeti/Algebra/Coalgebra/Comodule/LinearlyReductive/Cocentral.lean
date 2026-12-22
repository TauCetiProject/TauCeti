/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.CentralCharacter
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.GroupLike
import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Module
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Corestrict

/-!
# Cocentral images of linearly reductive coalgebras

Let `C` be a linearly reductive coalgebra over an algebraically closed field `k` and let
`f : C →ₗc[k] D` be a cocentral morphism of coalgebras, in the sense of
`TauCeti.Algebra.Coalgebra.Comodule.CentralCharacter`. Then the image of `f` lies in the span of
the group-like elements of `D`; if `f` is surjective, `D` is spanned by its group-like elements.

The regular comodule of `C` is the sum of its simple right coideals. On each of them the
corestricted coaction is `s ↦ s ⊗ χ` for a group-like element `χ` of `D`, the central character,
and applying the counit to the first factor gives `f s = ε(s) χ`.

For coordinate Hopf algebras this says that a central closed subgroup of a linearly reductive
affine group over an algebraically closed field is diagonalizable.

## Main declarations

* `TauCeti.Coalgebra.IsLinearlyReductive.range_le_span_groupLike_of_cocentral`: the image of a
  cocentral morphism out of a linearly reductive coalgebra is spanned by group-like elements.
* `TauCeti.Coalgebra.IsLinearlyReductive.groupLikeSetSpan_eq_top_of_cocentral`: the target of a
  surjective cocentral morphism out of a linearly reductive coalgebra is spanned by its
  group-like elements.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 12.54.
* M. Sweedler, *Hopf Algebras* (1969), Chapter 14, on cosemisimple coalgebras.
-/

public section

open scoped TensorProduct

namespace TauCeti.Coalgebra.IsLinearlyReductive

universe u v

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
variable {D : Type*} [AddCommGroup D] [Module k D] [Coalgebra k D]

/-- **The image of a cocentral morphism out of a linearly reductive coalgebra over an
algebraically closed field is spanned by group-like elements.** -/
theorem range_le_span_groupLike_of_cocentral (hC : IsLinearlyReductive.{u, v, u} k C)
    (f : C →ₗc[k] D)
    (hf : ∀ x : C, TensorProduct.map f.toLinearMap LinearMap.id (Coalgebra.comul (R := k) x) =
      TensorProduct.map f.toLinearMap LinearMap.id
        (TensorProduct.comm k C C (Coalgebra.comul (R := k) x))) :
    LinearMap.range f.toLinearMap ≤
      Submodule.span k (Set.range (GroupLike.val (R := k) (A := D))) := by
  rw [LinearMap.range_eq_map, ← Subcomodule.top_toSubmodule (R := k) (C := C) (M := C),
    ← hC.sSup_atoms_eq_top, Subcomodule.sSup_toSubmodule, Submodule.map_iSup]
  refine iSup_le fun S ↦ ?_
  rintro _ ⟨s, hs, rfl⟩
  have := Subcomodule.isSimpleOrder_of_isAtom S.property
  obtain ⟨χ, hχ, -⟩ := Comodule.existsUnique_groupLike_corestrictCoact_eq_tmul
    (M := S.val) f hf
  -- The counit of `C`, restricted to the right coideal `S`, has `s` as its matrix coefficient.
  let ε : Module.Dual k S.val := Coalgebra.counit (R := k) (A := C) ∘ₗ S.val.subtype.toLinearMap
  let t : S.val := ⟨s, hs⟩
  have ht : Comodule.matrixCoefficient (C := C) ε t = s := by
    rw [← Comodule.matrixCoefficient_map, Subcomodule.subtype_apply,
      Comodule.matrixCoefficient_counit_self]
  have hfs : f s = ε t • (χ : D) := by
    let _ : Comodule k D S.val := Comodule.Corestrict f
    rw [← ht, ← f.matrixCoefficient_corestrict, Comodule.matrixCoefficient_def (C := D),
      Comodule.corestrict_coact_apply, ← Comodule.corestrictCoact_apply, hχ,
      TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.id_apply]
  exact hfs ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨χ, rfl⟩)

/-- **The target of a surjective cocentral morphism out of a linearly reductive coalgebra over an
algebraically closed field is spanned by its group-like elements.** -/
theorem groupLikeSetSpan_eq_top_of_cocentral (hC : IsLinearlyReductive.{u, v, u} k C)
    (f : C →ₗc[k] D)
    (hf : ∀ x : C, TensorProduct.map f.toLinearMap LinearMap.id (Coalgebra.comul (R := k) x) =
      TensorProduct.map f.toLinearMap LinearMap.id
        (TensorProduct.comm k C C (Coalgebra.comul (R := k) x)))
    (hsurj : Function.Surjective f) :
    Subcoalgebra.groupLikeSetSpan (R := k) (C := D) Set.univ = ⊤ := by
  rw [Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top, eq_top_iff,
    ← LinearMap.range_eq_top_of_surjective f.toLinearMap hsurj]
  exact hC.range_le_span_groupLike_of_cocentral f hf

end TauCeti.Coalgebra.IsLinearlyReductive
