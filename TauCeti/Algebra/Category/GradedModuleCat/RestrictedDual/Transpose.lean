/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.RestrictedDual.Functor

/-!
# Transposing balanced pairings between graded modules

An equivariant graded pairing into the ground ring can be read in either variable.
Transposition again has finite degree support because each vector does.

Adapted from the unpublished `RestrictedDualTranspose.lean` by The Tau Ceti contributors
(Git tree `573d8309e28d3a0ca0d0391df45a313c71f59df3`).
-/

public noncomputable section

namespace TauCeti.GradedModuleCat

open CategoryTheory MulOpposite
universe u v
variable {k : Type u} {A B : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
    [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℬ]
    (e : B →ₐ[k] Aᵐᵒᵖ) (he : ∀ i (b : B), b ∈ ℬ i → (e b).unop ∈ 𝒜 i)
    (d : A →ₐ[k] Bᵐᵒᵖ) (hd : ∀ i (a : A), a ∈ 𝒜 i → (d a).unop ∈ ℬ i)
    (inv : ∀ a, (e (d a).unop).unop = a)
    {M : GradedModuleCat.{max u v} 𝒜} {N : GradedModuleCat.{max u v} ℬ}

private def transposeValues (g : N ⟶ restrictedDual e he M) : M →ₗ[k] Module.Dual k N :=
  ((restrictedDualEval e he M).comp (g.hom.restrictScalars k)).flip

omit [DirectSum.Decomposition 𝒜] in
private theorem transpose_piece (g : N ⟶ restrictedDual e he M) {p : ℤ} {m : M}
    (hm : m ∈ M.grading.piece p) : transposeValues e he g m ∈ N.grading.homPiece k p := by
  rw [InternalGrading.mem_homPiece_iff]
  intro j n hn hj
  exact (mem_restrictedDual_piece_iff e he M j (g.hom n)).1 (map_mem g hn) p m hm (by omega)

omit [DirectSum.Decomposition 𝒜] in
private theorem transpose_mem (g : N ⟶ restrictedDual e he M) (m : M) :
    transposeValues e he g m ∈ restrictedDualCarrier N := by
  induction m using DirectSum.Decomposition.inductionOn M.grading.piece with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | homogeneous x => exact mem_restrictedDualCarrier_of_homogeneous (transpose_piece e he g x.prop)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- Transpose an equivariant graded pairing with opposed coefficient actions. -/
def restrictedTranspose (g : N ⟶ restrictedDual e he M) : M ⟶ restrictedDual d hd N := by
  let val (m : M) := restrictedDualLift d hd (transposeValues e he g m) (transpose_mem e he g m)
  have hv (m : M) (n : N) :
      restrictedDualEval d hd N (val m) n = restrictedDualEval e he M (g.hom n) m :=
    LinearMap.congr_fun (restrictedDualEval_lift _ _ _ _) n
  exact ofHom {
    toFun := val
    map_add' x y := restrictedDualEval_injective d hd N (LinearMap.ext fun n => by simp [hv])
    map_smul' a m := restrictedDualEval_injective d hd N (LinearMap.ext fun n => by
      -- Expose the local function in the scalar law of the unbundled map.
      change restrictedDualEval d hd N (val (a • m)) n = restrictedDualEval d hd N (a • val m) n
      rw [hv, restrictedDualEval_smul, hv, g.hom.map_smul, restrictedDualEval_smul, inv]) }
    (LinearMap.isHomogeneous_def.mpr fun p m hm => by
      rw [add_zero]
      exact (mem_restrictedDual_piece_iff d hd N p _).2 fun j n hn hj =>
        (hv m n).trans ((mem_restrictedDual_piece_iff e he M j _).1
          (map_mem g hn) p m hm (by omega)))

/-- Transposition exchanges the arguments of the ground-valued pairing. -/
@[simp] theorem restrictedDualEval_transpose (g : N ⟶ restrictedDual e he M) (m : M) (n : N) :
    restrictedDualEval d hd N ((restrictedTranspose e he d hd inv g).hom m) n =
      restrictedDualEval e he M (g.hom n) m := by
  unfold restrictedTranspose
  rw [hom_ofHom]
  exact LinearMap.congr_fun (restrictedDualEval_lift _ _ _ _) n

end TauCeti.GradedModuleCat
