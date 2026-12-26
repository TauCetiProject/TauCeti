/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import TauCeti.Algebra.Module.Filtration.Basic
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Bilinear maps on graded pieces

A bilinear map `f : M × N → P` which respects increasing filtrations of the three modules, that is
`f (F p, G q) ⊆ H (p + q)`, induces bilinear maps `gr_p F × gr_q G → gr_(p + q) H` on the graded
pieces. For `f` the universal bilinear map to `M ⊗ N` and `H` the tensor product filtration, these
are the maps `gr_p F ⊗ gr_q G → gr_(p + q) (M ⊗ N)`.

The annihilators `p ↦ (F (-p - 1))^⊥` of the steps of a filtration `F` of `M` form a filtration of
the dual module, the *dual filtration*. Evaluation pairs its graded piece of degree `p` with the
graded piece of `F` of degree `-p`.

## Main definitions

* `TauCeti.GradedPiece.map₂`: the bilinear map on graded pieces induced by a filtered bilinear map.
* `TauCeti.GradedPiece.dualAnnihilatorToDual`: the map from a graded piece of the dual filtration to
  the dual of the graded piece of opposite degree, given by evaluation.

## Main results

* `TauCeti.GradedPiece.iSup_range_lift_map₂_eq_top`: if `H n` is the sum of the images of
  `F p × G (n - p)`, then the images of `gr_p F ⊗ gr_(n - p) G` span `gr_n H`.
* `TauCeti.GradedPiece.dualAnnihilatorToDual_injective`: the evaluation pairing separates the points
  of the graded pieces of the dual filtration.
* `TauCeti.GradedPiece.dualAnnihilatorToDual_comp_map`: the evaluation pairing is natural.
-/

public section

namespace TauCeti

open scoped TensorProduct

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {F : ℤ → Submodule R M} {G : ℤ → Submodule R N}
  {H : ℤ → Submodule R P}

/-- The bilinear map `gr_p F × gr_q G → gr_r H`, for `p + q = r`, induced by a bilinear map which
respects the filtrations. -/
noncomputable def GradedPiece.map₂ (f : M →ₗ[R] N →ₗ[R] P)
    (hf : ∀ p q, Submodule.map₂ f (F p) (G q) ≤ H (p + q)) {p q r : ℤ} (h : p + q = r) :
    GradedPiece F p →ₗ[R] GradedPiece G q →ₗ[R] GradedPiece H r :=
  have hmem {a b c : ℤ} (hab : a + b = c) {x : M} (hx : x ∈ F a) {y : N} (hy : y ∈ G b) :
      f x y ∈ H c := hab ▸ hf a b (Submodule.apply_mem_map₂ f hx hy)
  (LinearMap.mk₂ R (fun (x : F p) (y : G q) ↦
      (Submodule.Quotient.mk ⟨f x y, hmem h x.property y.property⟩ : GradedPiece H r))
    (fun x₁ x₂ y ↦ by
      rw [← Submodule.Quotient.mk_add]
      exact congrArg _ (Subtype.ext (f.map_add₂ x₁ x₂ y)))
    (fun c x y ↦ by
      rw [← Submodule.Quotient.mk_smul]
      exact congrArg _ (Subtype.ext (f.map_smul₂ c x y)))
    (fun x y₁ y₂ ↦ by
      rw [← Submodule.Quotient.mk_add]
      exact congrArg _ (Subtype.ext ((f x).map_add y₁ y₂)))
    (fun c x y ↦ by
      rw [← Submodule.Quotient.mk_smul]
      exact congrArg _ (Subtype.ext ((f x).map_smul c y)))).liftQ₂ _ _
    (fun _ hx ↦ LinearMap.mem_ker.2 <| LinearMap.ext fun y ↦
      (Submodule.Subquotient.mk_eq_zero_iff _).2 (hmem (by omega) hx y.property))
    (fun _ hy ↦ LinearMap.mem_ker.2 <| LinearMap.ext fun x ↦
      (Submodule.Subquotient.mk_eq_zero_iff _).2 (hmem (by omega) x.property hy))

/-- The induced map sends the classes of `x` and `y` to the class of `f x y`. -/
@[simp]
theorem GradedPiece.map₂_mk_mk (f : M →ₗ[R] N →ₗ[R] P)
    (hf : ∀ p q, Submodule.map₂ f (F p) (G q) ≤ H (p + q)) {p q r : ℤ} (h : p + q = r)
    (x : F p) (y : G q) :
    GradedPiece.map₂ f hf h (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk
        ⟨f x y, h ▸ hf p q (Submodule.apply_mem_map₂ f x.property y.property)⟩ := by
  rw [GradedPiece.map₂, LinearMap.liftQ₂_mk, LinearMap.mk₂_apply]

/-- If the step `H n` is the sum of the images of `F p × G (n - p)` under `f`, then the images of
`gr_p F ⊗ gr_(n - p) G` under the maps induced by `f` span `gr_n H`. -/
theorem GradedPiece.iSup_range_lift_map₂_eq_top (f : M →ₗ[R] N →ₗ[R] P)
    (hf : ∀ p q, Submodule.map₂ f (F p) (G q) ≤ H (p + q)) {n : ℤ}
    (hn : H n ≤ ⨆ p, Submodule.map₂ f (F p) (G (n - p))) :
    ⨆ p, LinearMap.range (TensorProduct.lift (map₂ f hf (add_sub_cancel p n))) = ⊤ := by
  set S := ⨆ p, LinearMap.range (TensorProduct.lift (map₂ f hf (add_sub_cancel p n)))
  have hS : H n ≤ (S.comap (Submodule.mkQ _)).map (H n).subtype :=
    hn.trans <| iSup_le fun p ↦ Submodule.map₂_le.2 fun x hx y hy ↦
      ⟨⟨f x y, add_sub_cancel p n ▸ hf p _ (Submodule.apply_mem_map₂ f hx hy)⟩,
        Submodule.mem_iSup_of_mem p
          ⟨Submodule.Quotient.mk ⟨x, hx⟩ ⊗ₜ Submodule.Quotient.mk ⟨y, hy⟩, by
            rw [TensorProduct.lift.tmul, map₂_mk_mk, Submodule.mkQ_apply]⟩, rfl⟩
  refine eq_top_iff.2 fun z _ ↦ ?_
  induction z using Submodule.Quotient.induction_on with | _ z
  obtain ⟨z', hz', hzz'⟩ := hS z.property
  exact Subtype.ext hzz' ▸ hz'

/-! ### The dual filtration -/

section Dual

variable (F) in
/-- Evaluation, as a map from the graded piece of degree `p` of the dual filtration
`a ↦ (F (-a - 1))^⊥` to the dual of `gr_q F`, for `p + q = 0`. -/
noncomputable def GradedPiece.dualAnnihilatorToDual {p q : ℤ} (h : p + q = 0) :
    GradedPiece (fun a ↦ (F (-a - 1)).dualAnnihilator) p →ₗ[R] Module.Dual R (GradedPiece F q) :=
  ((LinearMap.id : Module.Dual R M →ₗ[R] M →ₗ[R] R).domRestrict₁₂ _ _).liftQ₂ _ _
    (fun l hl ↦ LinearMap.mem_ker.2 <| LinearMap.ext fun x ↦ by
      rw [LinearMap.domRestrict₁₂_apply, LinearMap.id_apply, LinearMap.zero_apply]
      exact (Submodule.mem_dualAnnihilator _).1 (Submodule.mem_comap.1 hl) x
        ((show q = -(p - 1) - 1 by omega) ▸ x.property))
    (fun x hx ↦ LinearMap.mem_ker.2 <| LinearMap.ext fun l ↦ by
      rw [LinearMap.flip_apply, LinearMap.domRestrict₁₂_apply, LinearMap.id_apply,
        LinearMap.zero_apply]
      exact (Submodule.mem_dualAnnihilator _).1 l.property x
        ((show q - 1 = -p - 1 by omega) ▸ Submodule.mem_comap.1 hx))

/-- The class of a functional `l` pairs with the class of `x` to `l x`. -/
@[simp]
theorem GradedPiece.dualAnnihilatorToDual_mk_mk {p q : ℤ} (h : p + q = 0)
    (l : (F (-p - 1)).dualAnnihilator) (x : F q) :
    dualAnnihilatorToDual F h (Submodule.Quotient.mk l) (Submodule.Quotient.mk x) =
      (l : Module.Dual R M) x := by
  rw [dualAnnihilatorToDual, LinearMap.liftQ₂_mk, LinearMap.domRestrict₁₂_apply, LinearMap.id_apply]

/-- A class in a graded piece of the dual filtration is determined by its values on the graded piece
of `F` of opposite degree. -/
theorem GradedPiece.dualAnnihilatorToDual_injective {p q : ℤ} (h : p + q = 0) :
    Function.Injective (dualAnnihilatorToDual F h) := by
  refine (injective_iff_map_eq_zero _).2 fun l hl ↦ ?_
  induction l using Submodule.Quotient.induction_on with | _ l
  refine (Submodule.Subquotient.mk_eq_zero_iff l).2 ((Submodule.mem_dualAnnihilator _).2
    fun x hx ↦ ?_)
  rw [show -(p - 1) - 1 = q by omega] at hx
  rw [← dualAnnihilatorToDual_mk_mk h l ⟨x, hx⟩, hl, LinearMap.zero_apply]

/-- **Naturality of the evaluation pairing**: for a filtered map `u`, the map induced by the
transpose of `u` on the graded pieces of the dual filtrations corresponds to the transpose of the
map induced by `u`. -/
theorem GradedPiece.dualAnnihilatorToDual_comp_map (u : M →ₗ[R] N)
    (hu : ∀ p, F p ≤ (G p).comap u)
    (hu' : ∀ p, (G (-p - 1)).dualAnnihilator ≤ (F (-p - 1)).dualAnnihilator.comap u.dualMap :=
      fun p ↦ Submodule.map_le_iff_le_comap.1 ((Submodule.dualAnnihilator_map_dualMap_le _ _).trans
        (Submodule.dualAnnihilator_anti (hu (-p - 1)))))
    {p q : ℤ} (h : p + q = 0) :
    dualAnnihilatorToDual F h ∘ₗ map u.dualMap hu' p =
      (map u hu q).dualMap ∘ₗ dualAnnihilatorToDual G h := by
  refine LinearMap.ext fun l ↦ LinearMap.ext fun x ↦ ?_
  induction l using Submodule.Quotient.induction_on with | _ l
  induction x using Submodule.Quotient.induction_on with | _ x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.dualMap_apply, map_mk, map_mk,
    dualAnnihilatorToDual_mk_mk, dualAnnihilatorToDual_mk_mk, LinearMap.dualMap_apply]

end Dual

end TauCeti
