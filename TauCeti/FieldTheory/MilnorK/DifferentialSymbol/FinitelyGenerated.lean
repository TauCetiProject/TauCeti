/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import TauCeti.RingTheory.MilnorK.DifferentialSymbol
import TauCeti.FieldTheory.IntermediateField.Inclusion
import TauCeti.FieldTheory.MilnorK.FinitelyGenerated
import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basis
import TauCeti.RingTheory.Derivation.IntermediateField
import TauCeti.RingTheory.Kaehler.FinitelyGenerated

/-!
# The differential symbol at a finitely generated stage

Let `F / K` be a field extension. If a class `x ∈ K_nᴹ(F)` has vanishing differential symbol in the
forms on `F` over `K`, then `x` is the image of a class of a finitely generated subextension `E`
whose differential symbol already vanishes over `E`. This reduces the injectivity of the
differential symbol modulo `p` in characteristic `p` to finitely generated fields.

It is not enough to take for `E` a field over which `x` is defined, as `Ω[E⁄K] → Ω[F⁄K]` need not be
injective: in characteristic `p`, a transcendental element of `E` may become a `p`-th power in `F`.
Let `x` be defined over `K(S)` with `S` finite, and let `T ⊆ S` be such that the `dt`, for `t ∈ T`,
are a basis of the span of the `ds` in `Ω[F⁄K]`. A finitely generated `E` suffices to express each
`ds` through the `dt` over `E` (`TauCeti.KaehlerDifferential.exists_fg_forall_D_mem_span`). So
`dlog x` over `E` is a form on the span `W ⊆ Ω[E⁄K]` of the `dt`. These are linearly independent
over `F`, so the forms on `W` embed in the forms on `F`.

## Main results

* `TauCeti.MilnorK.exists_fg_dlog_eq_zero`: a class of `K_nᴹ(F)` with vanishing differential symbol
  comes from such a class of a finitely generated subextension.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge Studies in
  Advanced Mathematics 101 (2006), §9.5, for the theorem of Bloch, Kato and Gabber.
-/

public section

open KaehlerDifferential IntermediateField

namespace TauCeti

namespace MilnorK

variable {A k E : Type*} [CommRing A] [Field k] [Field E] [Algebra A E]

/-- If the differentials of the elements of a field `k` lie in a subspace `W` of `Ω[E⁄A]`, then the
differential symbols of the classes of `k` are forms on `W`. -/
private theorem dlog_map_mem_range_map_subtype (h : k →+* E) {W : Submodule E Ω[E⁄A]}
    (hW : ∀ a, D A E (h a) ∈ W) (x : MilnorK k) :
    dlog A (map h x) ∈ (_root_.ExteriorAlgebra.map W.subtype).range := by
  induction x using MilnorK.induction_on_symbol with
  | symbol l =>
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [symbol_cons, _root_.map_mul, _root_.map_mul, map_ofUnit, dlog_ofUnit]
      refine mul_mem (Subalgebra.smul_mem _ ?_ _) ih
      exact ⟨_root_.ExteriorAlgebra.ι E ⟨_, hW a⟩, by simp⟩
  | zero => simp
  | add x y hx hy =>
    rw [_root_.map_add, _root_.map_add]
    exact add_mem hx hy
  | zsmul n x hx =>
    rw [map_zsmul, map_zsmul]
    exact zsmul_mem hx n

variable (K : Type*) {F : Type*} [Field K] [Field F] [Algebra K F]

/-- **Vanishing of the differential symbol at a finitely generated stage.** Let `F / K` be
a field extension. Every class of `K_nᴹ(F)` with vanishing differential symbol is the image of a
class with vanishing differential symbol of a finitely generated subextension. -/
theorem exists_fg_dlog_eq_zero {n : ℕ} {x : MilnorK F} (hx : x ∈ degree F n)
    (h : dlog K x = 0) :
    ∃ E : IntermediateField K F, E.FG ∧ ∃ y ∈ degree E n,
      map (algebraMap E F) y = x ∧ dlog K y = 0 := by
  obtain ⟨_, ⟨S, rfl⟩, x, hx', rfl⟩ := exists_fg_map_algebraMap_eq K hx
  obtain ⟨T, -, -, hST, hT⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty F (D K F)) (Set.empty_subset (S : Set F))
  obtain ⟨E, hE, hSE⟩ :=
    KaehlerDifferential.exists_fg_forall_D_mem_span S.finite_toSet (Set.image_subset_iff.1 hST)
  have hle : adjoin K (S : Set F) ≤ E := adjoin_le_iff.2 fun s hs ↦ (hSE s hs).1
  refine ⟨E, hE, map (inclusion hle : _ →+* E) x, map_mem_degree _ hx', ?_, ?_⟩
  · rw [map_map, algebraMap_comp_inclusion]
  -- The differentials over `E` of the elements of `K(S)` lie in the span `W` of the `dt`.
  let v (t : (Subtype.val : E → F) ⁻¹' T) : Ω[E⁄K] := D K E t
  let W : Submodule E Ω[E⁄K] := Submodule.span E (Set.range v)
  have hW (a : adjoin K (S : Set F)) : D K E ((inclusion hle : _ →+* E) a) ∈ W := by
    refine (D K E).map_mem_of_mem_adjoin (E := K) W (s := Subtype.val ⁻¹' (S : Set F))
      (fun r ↦ (D K E).map_algebraMap r) (fun s hs ↦ ?_) ?_
    · simpa only [W, v, ← Set.image_eq_range] using (hSE s hs).2
    · have ha : (a : F) ∈ (adjoin K (Subtype.val ⁻¹' (S : Set F))).map E.val := by
        rw [adjoin_map]
        refine (adjoin_le_iff.2 fun s hs ↦ ?_ : adjoin K (S : Set F) ≤ _) a.property
        exact subset_adjoin _ _ ⟨⟨s, (hSE s hs).1⟩, hs, rfl⟩
      obtain ⟨e, he, hea⟩ := ha
      exact (Subtype.ext hea : e = inclusion hle a) ▸ he
  obtain ⟨η, hη⟩ := (AlgHom.mem_range _).1 (dlog_map_mem_range_map_subtype _ hW x)
  -- The forms on `W` embed in the forms on `F`, since the `dt` are independent over `F`.
  let g := mapSemilinear E.val ∘ₛₗ W.subtype
  have hg : Function.Injective (_root_.ExteriorAlgebra.semilinearMap g) :=
    _root_.ExteriorAlgebra.semilinearMap_injective_of_linearIndependent
      E.val.toRingHom.injective g
      (v := fun t ↦ ⟨v t, Submodule.subset_span ⟨t, rfl⟩⟩)
      ((Submodule.span_range_subtype_eq_top_iff W fun t ↦ Submodule.subset_span ⟨t, rfl⟩).2 rfl)
      (by
        have := hT.comp (fun t : (Subtype.val : E → F) ⁻¹' T ↦ (⟨t, t.property⟩ : T))
          fun t t' htt' ↦ Subtype.ext (Subtype.ext congr(($htt' : F)))
        convert this using 1
        ext t
        exact mapSemilinear_D E.val (t : E))
  have hval : (E.val : E →+* F) = algebraMap E F := RingHom.ext fun a ↦ by simp
  have hη' : (_root_.ExteriorAlgebra.map W.subtype).toRingHom η =
      dlog K (map (inclusion hle : _ →+* E) x) := by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hη]
  have hη0 : η = 0 := hg <| by
    rw [_root_.ExteriorAlgebra.semilinearMap_comp_apply,
      _root_.ExteriorAlgebra.semilinearMap_linearMap, map_zero, hη',
      ← KaehlerDeRham.map_eq_semilinearMap, map_dlog, map_map, hval,
      algebraMap_comp_inclusion, h]
  rw [← hη, hη0, map_zero]

end MilnorK

end TauCeti
