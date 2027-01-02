/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Convolution.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Sites.Limits
public import TauCeti.Data.Fin.PartialProd
import TauCeti.CategoryTheory.Monoidal.Cartesian.Pi
import TauCeti.CategoryTheory.Monoidal.Cartesian.Pullback
import TauCeti.CategoryTheory.Sites.Grothendieck
import TauCeti.CategoryTheory.Sites.Limits
import TauCeti.Data.Fin.Tuple.Basic

/-!
# Finite chains of modifications on the loop Grassmannian

Use absolute positions to describe the unrestricted convolution Grassmannian. A chain
of length `r` records the position after each of the `r` modifications, starting from
the standard point. Two consecutive positions recover a balanced pair by
`convolutionGrassmannianIso`. In particular the second entry in a representative
`(g, x)` of that pair is relative to the trivialization `g`.

The pullback theorem `isPullback_convolutionChain` identifies this description
recursively with gluing the two-step twisted products along their common positions.
It applies to fpqc sheaves, so no global choice of loop representatives is required.
The last position gives the convolution map. Selecting a subsequence composes the
intervening modifications.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  (1.2.12)–(1.2.15).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.HopfAlgebra

universe u v

noncomputable section

variable (k : Type u) [CommRing k] (H : Type v) [Semiring H] [_root_.HopfAlgebra k H]

/-- The `r`-fold convolution Grassmannian in absolute positions. The empty chain is
the empty product. -/
abbrev convolutionChain (r : ℕ) : Sheaf (CommAlgCat.fpqcTopology k) (Type (max (u + 1) v)) :=
  ∏ᶜ fun _ : Fin r ↦ loopGrassmannian k H

/-- The position after modification number `i`, numbered from zero. -/
abbrev convolutionChainπ {r : ℕ} (i : Fin r) : convolutionChain k H r ⟶ loopGrassmannian k H :=
  Pi.π (fun _ : Fin r ↦ loopGrassmannian k H) i

/-- Convolution sends a nonempty chain to its endpoint. -/
def convolutionChainMul (n : ℕ) : convolutionChain k H (n + 1) ⟶ loopGrassmannian k H :=
  convolutionChainπ k H (Fin.last n)

/-- The convolution map is the projection to the last position. -/
theorem convolutionChainMul_def (n : ℕ) :
    convolutionChainMul k H n = convolutionChainπ k H (Fin.last n) :=
  (rfl)

/-- Record the positions indexed by `f`. Increasing injections forget intermediate
positions, and consecutive equal indices insert identity modifications. -/
def convolutionChainSelect {r s : ℕ} (f : Fin s → Fin r) :
    convolutionChain k H r ⟶ convolutionChain k H s :=
  (piConst.obj (loopGrassmannian k H)).map (TypeCat.ofHom f).op

/-- Selection reads the indicated original position. -/
@[reassoc (attr := simp)]
theorem convolutionChainSelect_π {r s : ℕ} (f : Fin s → Fin r) (i : Fin s) :
    convolutionChainSelect k H f ≫ convolutionChainπ k H i =
      convolutionChainπ k H (f i) := by
  simp [convolutionChainSelect, convolutionChainπ, piConst]

/-- Selecting all positions in order leaves the chain unchanged. -/
@[simp]
theorem convolutionChainSelect_id (r : ℕ) :
    convolutionChainSelect k H (id : Fin r → Fin r) = 𝟙 _ :=
  Pi.hom_ext _ _ fun i ↦ by simp

/-- Successive selections compose by composing the indexing functions. -/
@[reassoc (attr := simp)]
theorem convolutionChainSelect_comp {r s t : ℕ} (f : Fin s → Fin r) (g : Fin t → Fin s) :
    convolutionChainSelect k H f ≫ convolutionChainSelect k H g =
      convolutionChainSelect k H (f ∘ g) :=
  Pi.hom_ext _ _ fun i ↦ by simp

/-- Convolution after selection reads the last selected position. -/
@[reassoc (attr := simp)]
theorem convolutionChainSelect_mul {r n : ℕ} (f : Fin (n + 1) → Fin r) :
    convolutionChainSelect k H f ≫ convolutionChainMul k H n =
      convolutionChainπ k H (f (Fin.last n)) := by
  rw [convolutionChainMul_def, convolutionChainSelect_π]

/-- Extract the twisted pair determined by two positions. For consecutive indices
this remembers the preceding position and the next modification relative to it. -/
def convolutionChainPair {r : ℕ} (i j : Fin r) :
    convolutionChain k H r ⟶ convolutionGrassmannian k H :=
  lift (convolutionChainπ k H i) (convolutionChainπ k H j) ≫
    (convolutionGrassmannianIso k H).inv

@[reassoc (attr := simp)]
theorem convolutionChainPair_fst {r : ℕ} (i j : Fin r) :
    convolutionChainPair k H i j ≫ convolutionGrassmannianFst k H =
      convolutionChainπ k H i := by
  simp [convolutionChainPair]

@[reassoc (attr := simp)]
theorem convolutionChainPair_mul {r : ℕ} (i j : Fin r) :
    convolutionChainPair k H i j ≫ convolutionGrassmannianMul k H =
      convolutionChainπ k H j := by
  simp [convolutionChainPair]

/-- Extracting a pair after selection reads the two indicated original positions. -/
@[reassoc (attr := simp)]
theorem convolutionChainSelect_pair {r s : ℕ} (f : Fin s → Fin r) (i j : Fin s) :
    convolutionChainSelect k H f ≫ convolutionChainPair k H i j =
      convolutionChainPair k H (f i) (f j) := by
  apply convolutionGrassmannian_ext <;> simp

/-- Gluing a two-step convolution to a chain at their shared position produces
the chain one step longer. The tail retains all but the first absolute position. -/
theorem isPullback_convolutionChain (n : ℕ) :
    IsPullback (convolutionChainPair k H (0 : Fin (n + 2)) 1)
      (convolutionChainSelect k H (@Fin.succ (n + 1)))
      (convolutionGrassmannianMul k H) (convolutionChainπ k H 0) := by
  -- Swap the head and tail so the shared position is read from the first factor.
  let braid : BraidedCategory (Sheaf (CommAlgCat.fpqcTopology k) (Type (max (u + 1) v))) :=
    .ofCartesianMonoidalCategory
  have swap (X Y : Sheaf (CommAlgCat.fpqcTopology k) (Type (max (u + 1) v))) :
      (β_ X Y).hom = lift (snd X Y) (fst X Y) := (@lift_snd_fst _ _ _ braid X Y).symm
  refine (isPullback_fst_whiskerRight (convolutionChainπ k H (0 : Fin (n + 1)))
    (loopGrassmannian k H)).flip.of_iso'
    (piFinSuccIso (fun _ : Fin (n + 2) ↦ loopGrassmannian k H) ≪≫ β_ _ _)
    (convolutionGrassmannianIso k H ≪≫ β_ _ _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · apply CartesianMonoidalCategory.hom_ext <;>
      simp [swap, convolutionGrassmannianIso_hom, convolutionChainπ]
  · refine Pi.hom_ext _ _ fun i ↦ ?_
    simp only [Iso.trans_hom, Iso.refl_hom, Category.comp_id, Category.assoc,
      convolutionChainSelect_π]
    simp [swap, convolutionChainπ]
  · simp [swap, convolutionGrassmannianIso_hom]
  · simp

/-- One modification is determined by its endpoint. -/
instance isIso_convolutionChainπ_one (i : Fin 1) : IsIso (convolutionChainπ k H i) := by
  rw [Subsingleton.elim i (default : Fin 1), convolutionChainπ, ← productUniqueIso_hom]
  infer_instance

/-- In length two the chain recovers the original balanced quotient. -/
instance isIso_convolutionChainPair_two :
    IsIso (convolutionChainPair k H (0 : Fin 2) 1) :=
  (isPullback_convolutionChain k H 0).isIso_fst_of_isIso (isIso_convolutionChainπ_one k H 0)

section Sections

variable {r : ℕ} (A : (CommAlgCat.{u} k)ᵒᵖᵒᵖ)

/-- On sections, selection reindexes the tuple of positions. -/
@[simp]
theorem convolutionChainπ_app_select {s : ℕ} (f : Fin s → Fin r)
    (x : (convolutionChain k H r).obj.obj A) (i : Fin s) :
    (convolutionChainπ k H i).hom.app A ((convolutionChainSelect k H f).hom.app A x) =
      (convolutionChainπ k H (f i)).hom.app A x := by
  rw [← Sheaf.comp_hom_app_apply, convolutionChainSelect_π]

/-- A section of the convolution Grassmannian is a tuple of absolute positions. -/
def convolutionChainEquiv (r : ℕ) :
    (convolutionChain k H r).obj.obj A ≃ (Fin r → (loopGrassmannian k H).obj.obj A) :=
  Sheaf.fanSectionsEquiv (productIsProduct fun _ : Fin r ↦ loopGrassmannian k H) A

@[simp]
theorem convolutionChainEquiv_apply (x : (convolutionChain k H r).obj.obj A) (i : Fin r) :
    convolutionChainEquiv k H A r x i = (convolutionChainπ k H i).hom.app A x :=
  Sheaf.fanSectionsEquiv_apply (productIsProduct fun _ : Fin r ↦ loopGrassmannian k H) A x i

@[simp]
theorem convolutionChainπ_app_equiv_symm (a : Fin r → (loopGrassmannian k H).obj.obj A)
    (i : Fin r) :
    (convolutionChainπ k H i).hom.app A ((convolutionChainEquiv k H A r).symm a) = a i := by
  rw [← convolutionChainEquiv_apply, Equiv.apply_symm_apply]

/-- A sequence of relative loops determines a chain by taking the classes of the
successive ordered products. -/
def convolutionChainOfLoops (g : Fin r → (loopGroup k H).obj A.unop.unop) :
    (convolutionChain k H r).obj.obj A :=
  (convolutionChainEquiv k H A r).symm fun i ↦
    (loopGrassmannianProjection k H).app A (ULift.up (Fin.partialProd g i.succ))

@[simp]
theorem convolutionChainπ_app_ofLoops (g : Fin r → (loopGroup k H).obj A.unop.unop)
    (i : Fin r) :
    (convolutionChainπ k H i).hom.app A (convolutionChainOfLoops k H A g) =
      (loopGrassmannianProjection k H).app A (ULift.up (Fin.partialProd g i.succ)) :=
  convolutionChainπ_app_equiv_symm k H A _ i

/-- Convolution multiplies the relative loop representatives in order. -/
@[simp]
theorem convolutionChainMul_app_ofLoops {n : ℕ}
    (g : Fin (n + 1) → (loopGroup k H).obj A.unop.unop) :
    (convolutionChainMul k H n).hom.app A (convolutionChainOfLoops k H A g) =
      (loopGrassmannianProjection k H).app A (ULift.up (List.ofFn g).prod) := by
  rw [convolutionChainMul, convolutionChainπ_app_ofLoops]
  rw [Fin.succ_last, Fin.partialProd_last_eq_prod_ofFn]

/-- Two sequences represent the same chain precisely when all their prefix products
differ on the right by positive loops. -/
theorem convolutionChainOfLoops_eq_iff (g g' : Fin r → (loopGroup k H).obj A.unop.unop) :
    convolutionChainOfLoops k H A g = convolutionChainOfLoops k H A g' ↔
      ∀ i : Fin r, (Fin.partialProd g i.succ)⁻¹ * Fin.partialProd g' i.succ ∈
        ((positiveLoopToLoop k H).app A.unop.unop).hom.range := by
  rw [← (convolutionChainEquiv k H A r).injective.eq_iff, funext_iff]
  simp only [convolutionChainEquiv_apply, convolutionChainπ_app_ofLoops,
    loopGrassmannianProjection_app_eq_iff]

/-- Every chain admits a simultaneous sequence of relative loop representatives
on an fpqc cover. -/
theorem exists_locally_convolutionChainOfLoops (x : (convolutionChain k H r).obj.obj A) :
    ∃ S ∈ CommAlgCat.fpqcTopology k A.unop, ∀ ⦃B⦄ (f : B ⟶ A.unop), S f →
      ∃ g : Fin r → (loopGroup k H).obj B.unop,
        convolutionChainOfLoops k H (Opposite.op B) g =
          (convolutionChain k H r).obj.map f.op x := by
  let J := CommAlgCat.fpqcTopology k
  let S := fun i : Fin r ↦ Presheaf.imageSieve (loopGrassmannianProjection k H)
    ((convolutionChainπ k H i).hom.app A x)
  refine ⟨⨅ i, S i, J.iInf_mem fun i ↦ Presheaf.imageSieve_mem J _ _, ?_⟩
  intro B f hf
  have h (i : Fin r) : S i f := (iInf_le S i) _ hf
  simp only [S, Presheaf.imageSieve_apply] at h
  choose a ha using h
  let b : Fin r → (loopGroup k H).obj B.unop := fun i ↦ (a i).down
  let c : Fin (r + 1) → (loopGroup k H).obj B.unop := Fin.cons 1 b
  let g := fun i : Fin r ↦ (c i.castSucc)⁻¹ * b i
  have hg : Fin.partialProd g = Fin.cons 1 b := Fin.partialProd_inv_cons_one_mul b
  refine ⟨g, (convolutionChainEquiv k H _ r).injective (funext fun i ↦ ?_)⟩
  rw [convolutionChainEquiv_apply, convolutionChainπ_app_ofLoops, hg, convolutionChainEquiv_apply,
    NatTrans.naturality_apply]
  simpa only [b, Fin.cons_succ, ULift.up_down] using ha i

/-- Restriction takes each relative loop to its image. -/
@[simp]
theorem convolutionChain_map_ofLoops {B : (CommAlgCat.{u} k)ᵒᵖᵒᵖ} (f : A ⟶ B)
    (g : Fin r → (loopGroup k H).obj A.unop.unop) :
    (convolutionChain k H r).obj.map f (convolutionChainOfLoops k H A g) =
      convolutionChainOfLoops k H B (fun i ↦ (loopGroup k H).map f.unop.unop (g i)) := by
  apply (convolutionChainEquiv k H B r).injective
  funext i
  rw [convolutionChainEquiv_apply, NatTrans.naturality_apply, convolutionChainπ_app_ofLoops,
    loopGrassmannian_map_projection_app, convolutionChainEquiv_apply, convolutionChainπ_app_ofLoops]
  exact congrArg (fun z ↦ (loopGrassmannianProjection k H).app B (ULift.up z))
    (Fin.map_partialProd ((loopGroup k H).map f.unop.unop).hom g i.succ)

/-- Forgetting a position multiplies the two adjacent relative loops, or drops the
last loop if the forgotten position is the endpoint. -/
@[simp]
theorem convolutionChainSelect_succAbove_app_ofLoops {n : ℕ} (a : Fin (n + 1))
    (g : Fin (n + 1) → (loopGroup k H).obj A.unop.unop) :
    (convolutionChainSelect k H a.succAbove).hom.app A (convolutionChainOfLoops k H A g) =
      convolutionChainOfLoops k H A (Fin.contractNth a (· * ·) g) := by
  apply (convolutionChainEquiv k H A n).injective
  funext i
  rw [convolutionChainEquiv_apply, convolutionChainπ_app_select,
    convolutionChainEquiv_apply, convolutionChainπ_app_ofLoops, convolutionChainπ_app_ofLoops,
    Fin.partialProd_contractNth g a, Function.comp_apply, Fin.succ_succAbove_succ]

/-- Forgetting the endpoint drops the final relative loop. -/
@[simp]
theorem convolutionChainSelect_castSucc_app_ofLoops {n : ℕ}
    (g : Fin (n + 1) → (loopGroup k H).obj A.unop.unop) :
    (convolutionChainSelect k H Fin.castSucc).hom.app A (convolutionChainOfLoops k H A g) =
      convolutionChainOfLoops k H A (Fin.init g) := by
  simpa only [Fin.succAbove_last, Fin.contractNth_last] using
    convolutionChainSelect_succAbove_app_ofLoops k H A (Fin.last n) g

/-- Forgetting the first position contracts the tuple at zero. -/
@[simp]
theorem convolutionChainSelect_succ_app_ofLoops {n : ℕ}
    (g : Fin (n + 1) → (loopGroup k H).obj A.unop.unop) :
    (convolutionChainSelect k H Fin.succ).hom.app A (convolutionChainOfLoops k H A g) =
      convolutionChainOfLoops k H A (Fin.contractNth 0 (· * ·) g) := by
  simpa only [Fin.succAbove_zero] using
    convolutionChainSelect_succAbove_app_ofLoops k H A 0 g

/-- The relative loop between any two positions is the inverse of the first
prefix product multiplied by the second. -/
theorem convolutionChainPair_app_ofLoops (i j : Fin r)
    (g : Fin r → (loopGroup k H).obj A.unop.unop) :
    (convolutionChainPair k H i j).hom.app A (convolutionChainOfLoops k H A g) =
      convolutionGrassmannianMk k H A (Fin.partialProd g i.succ)
        ((loopGrassmannianProjection k H).app A
          (ULift.up ((Fin.partialProd g i.succ)⁻¹ * Fin.partialProd g j.succ))) := by
  rw [convolutionChainPair, Sheaf.comp_hom_app_apply, Sheaf.lift_hom_app_apply,
    convolutionChainπ_app_ofLoops, convolutionChainπ_app_ofLoops,
    convolutionGrassmannianIso_inv_app_projection, smul_loopGrassmannianProjection_app]

/-- The pair at adjacent positions uses the prefix product as trivialization and
the next loop as relative modification. -/
@[simp]
theorem convolutionChainPair_castSucc_succ_app_ofLoops {n : ℕ} (i : Fin n)
    (g : Fin (n + 1) → (loopGroup k H).obj A.unop.unop) :
    (convolutionChainPair k H i.castSucc i.succ).hom.app A (convolutionChainOfLoops k H A g) =
      convolutionGrassmannianMk k H A (Fin.partialProd g i.castSucc.succ)
        ((loopGrassmannianProjection k H).app A (ULift.up (g i.succ))) := by
  rw [convolutionChainPair_app_ofLoops, Fin.partialProd_succ g i.succ, Fin.castSucc_succ,
    inv_mul_cancel_left]

/-- The first two positions recover the balanced pair of the first two loops. -/
@[simp]
theorem convolutionChainPair_zero_one_app_ofLoops {n : ℕ}
    (g : Fin (n + 2) → (loopGroup k H).obj A.unop.unop) :
    (convolutionChainPair k H 0 1).hom.app A (convolutionChainOfLoops k H A g) =
      convolutionGrassmannianMk k H A (g 0)
        ((loopGrassmannianProjection k H).app A (ULift.up (g 1))) := by
  simpa only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.partialProd_one] using
    convolutionChainPair_castSucc_succ_app_ofLoops k H A 0 g

end Sections

end

end TauCeti.HopfAlgebra
