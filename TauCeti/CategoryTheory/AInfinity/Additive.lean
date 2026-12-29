/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.AInfinity.Basic
public import TauCeti.CategoryTheory.Graded.MultiplicityFiltration
import TauCeti.Algebra.DirectSum.End.Basic
import TauCeti.Algebra.Homology.AInfinity.Algebra.Map
import TauCeti.Algebra.Homology.AInfinity.Algebra.TensorProduct
import TauCeti.Data.Fin.Tuple.Chain
import TauCeti.LinearAlgebra.Multilinear.Span

/-!
# The additive enlargement of an A-infinity category

Following Koenig, Külshammer and Ovsienko, *Quasi-hereditary algebras, exact Borel subalgebras,
A-infinity-categories and boxes*, §5.1, Lemma 5.1 (arXiv:1305.2315), use families of modules
as multiplicities. A morphism from `X` to `Y` is an element of the direct sum over pairs
`(i,j)` of `Hom(X i, Y j) ⊗ A(i,j)`. Only the second factor carries a nontrivial grading.
We use Tau Ceti’s usual sign for the operations throughout, without the extra global minus
sign in the suspended formula of §5.1.

`TauCeti.AInfinityCategory.additiveEnlargement` adjoins formal direct sums with arbitrary
multiplicity modules as a setting for one-sided twisted objects. Shifts, units and twists
are left to subsequent constructions. On elementary tensors the operations compose the
linear maps in Keller's order and apply the original operation to the second factors.
A mismatch at an intermediate object gives zero.

The construction uses no bases. Extend a linear map by zero to the direct sum of all the
multiplicities, keeping both the family and the object as labels. This embeds total morphisms
in the tensor product of the original total algebra with an ordinary endomorphism algebra.
The operations restrict to this submodule, so the Stasheff identities follow from
`TauCeti.AInfinityAlgebra.tensorDGAlgebra` and `TauCeti.AInfinityAlgebra.comap`.
-/

public section

open scoped TensorProduct DirectSum

namespace TauCeti

universe u v w z

open GradedLinearQuiver

namespace GradedLinearQuiver.AdditiveEnlargement

open DirectSum.Block hiding inclusion

noncomputable section

variable {R : Type w} [CommRing R] {C : Type u}

variable [GradedLinearQuiver.{u, v, w} R C]

section

omit [GradedLinearQuiver R C]

private abbrev Slot (R : Type w) [CommRing R] (C : Type u) :=
  AdditiveEnlargement.{u, w, z} R C × C

private abbrev space (p : Slot.{u, w, z} R C) := ↥(p.1.obj p.2)

private abbrev SumSpace (R : Type w) [CommRing R] (C : Type u) :=
  ⨁ p : Slot.{u, w, z} R C, space p

private abbrev EndSpace (R : Type w) [CommRing R] (C : Type u) :=
  Module.End R (SumSpace.{u, w, z} R C)

end

private abbrev Ambient (R : Type w) [CommRing R] (C : Type u)
    [GradedLinearQuiver.{u, v, w} R C] := TotalHom R C ⊗[R] EndSpace.{u, w, z} R C

private def embedComponent (X Y : AdditiveEnlargement.{u, w, z} R C) (p : C × C) :
    Component X Y p →ₗ[R] Ambient.{u, v, w, z} R C :=
  TensorProduct.map (homInclusion (R := R) p.1 p.2) (extend R space (X, p.1) (Y, p.2)) ∘ₗ
    (TensorProduct.comm R _ _).toLinearMap

private def embed :
    TotalHom R (AdditiveEnlargement.{u, w, z} R C) →ₗ[R] Ambient.{u, v, w, z} R C := by
  classical
  exact DirectSum.toModule R _ _ fun p ↦
    lift p.1 p.2 fun i j ↦ embedComponent p.1 p.2 (i, j)

private theorem embed_inclusion (X Y : AdditiveEnlargement.{u, w, z} R C) (i j : C)
    (f : X.obj i →ₗ[R] Y.obj j)
    (a : homModule (R := R) i j) :
    embed (homInclusion X Y (inclusion X Y i j (f ⊗ₜ[R] a))) =
      homInclusion i j a ⊗ₜ[R] extend R space (X, i) (Y, j) f := by
  classical
  rw [embed, homInclusion_eq_lof, DirectSum.toModule_lof, lift_inclusion]
  simp [embedComponent]

private def extract (X Y : AdditiveEnlargement.{u, w, z} R C) (i j : C) :
    (Ambient.{u, v, w, z} R C) →ₗ[R] Component X Y (i, j) :=
  (TensorProduct.comm R _ _).toLinearMap ∘ₗ
    TensorProduct.map (homProjection (R := R) i j) (restrict R space (X, i) (Y, j))

private theorem extract_embed (X Y : AdditiveEnlargement.{u, w, z} R C) (i j : C)
    (x : TotalHom R (AdditiveEnlargement.{u, w, z} R C)) :
    extract X Y i j (embed x) =
      projection X Y i j (homProjection X Y x) := by
  induction x using totalHom_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | homInclusion U W a =>
    induction a using hom_induction_on U W with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul k l f a =>
        rw [embed_inclusion]
        by_cases h : (U, W) = (X, Y)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          rw [homProjection_homInclusion]
          by_cases e : (k, l) = (i, j)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
            simp only [extract, LinearMap.comp_apply, TensorProduct.map_tmul,
              homProjection_homInclusion, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
              projection_inclusion]
            exact congrArg (fun g ↦ g ⊗ₜ[R] a) (restrict_extend R space (U, k) (W, l) f)
          · simp only [extract, LinearMap.comp_apply, TensorProduct.map_tmul,
              homProjection_homInclusion_of_ne e, TensorProduct.zero_tmul, map_zero,
              projection_inclusion_of_ne _ _ e]
        · have e : ((U, k), (W, l)) ≠ ((X, i), (Y, j)) :=
            fun he ↦ h (congrArg
                (fun p : Slot.{u, w, z} R C × Slot.{u, w, z} R C ↦ (p.1.1, p.2.1)) he)
          simp [extract, homProjection_homInclusion_of_ne h, restrict_extend_of_ne R space e]

private theorem embed_injective :
    Function.Injective (embed : TotalHom R (AdditiveEnlargement.{u, w, z} R C) →ₗ[R]
        Ambient.{u, v, w, z} R C) := by
  intro x y h
  refine totalHom_ext fun X Y ↦ hom_ext X Y fun i j ↦ ?_
  simpa only [extract_embed] using congrArg (extract X Y i j) h

variable (A : AInfinityCategory R C)

private def ambientAlgebra : AInfinityAlgebra R (Ambient.{u, v, w, z} R C) :=
  A.toAInfinityAlgebra.tensorDGAlgebra
    (isDGAlgebra_zero (trivialGrading R (EndSpace.{u, w, z} R C)))

private theorem embed_degree (n : ℤ) (x : TotalHom R (AdditiveEnlargement.{u, w, z} R C)) :
    embed x ∈ (ambientAlgebra A).grading.piece n ↔
        x ∈ (totalGrading R (AdditiveEnlargement.{u, w, z} R C)).piece n := by
  have hh : LinearMap.IsHomogeneous embed (totalGrading R (AdditiveEnlargement.{u, w, z} R C)).piece
      (ambientAlgebra A).grading.piece 0 := by
    refine LinearMap.isHomogeneous_def.mpr fun p y hy ↦ ?_
    rw [add_zero, ambientAlgebra, AInfinityAlgebra.tensorDGAlgebra_grading, A.grading_eq]
    classical
    refine totalGrading_piece_induction (P := fun t ↦ embed t ∈
      ((totalGrading R C).tensorProduct (InternalGrading.ofDecomposition
        (trivialGrading R (EndSpace.{u, w, z} R C)))).piece p) (by simp) (fun u v hu hv ↦ by
          rw [map_add]; exact Submodule.add_mem _ hu hv) (fun X Y b hb ↦ ?_) hy
    refine grading_piece_induction X Y (P := fun y ↦ embed (homInclusion X Y y) ∈
      ((totalGrading R C).tensorProduct (InternalGrading.ofDecomposition
        (trivialGrading R (EndSpace.{u, w, z} R C)))).piece p) (by simp) (fun u v hu hv ↦ by
          rw [map_add, map_add]; exact Submodule.add_mem _ hu hv) (fun i j f a ha ↦ ?_) hb
    rw [embed_inclusion]
    simpa using InternalGrading.tmul_mem_tensorProduct (totalGrading R C)
      (InternalGrading.ofDecomposition (trivialGrading R (EndSpace.{u, w, z} R C)))
      ((homInclusion_mem_totalGrading_piece_iff _ _).mpr ha)
      (show extend R space (X, i) (Y, j) f ∈
        (InternalGrading.ofDecomposition (trivialGrading R (EndSpace.{u, w, z} R C))).piece 0 by
          simp [InternalGrading.ofDecomposition_piece])
  exact ⟨fun h ↦ hh.mem_of_injective embed_injective (by simpa using h),
    fun h ↦ by simpa using hh.map_mem h⟩

private theorem ambient_m_inclusion {n : ℕ} (X Y : Fin n → AdditiveEnlargement.{u, w, z} R C)
    (s t : Fin n → C) (f : ∀ k, (X k).obj (s k) →ₗ[R] (Y k).obj (t k))
    (a : ∀ k, homModule (R := R) (s k) (t k)) :
    (ambientAlgebra A).m n (fun k ↦ embed (homInclusion (X k) (Y k)
      (inclusion _ _ (s k) (t k) (f k ⊗ₜ[R] a k)))) =
      A.m n (fun k ↦ homInclusion _ _ (a k)) ⊗ₜ[R]
        (List.ofFn fun k ↦ extend R space (X k, s k) (Y k, t k) (f k)).prod := by
  refine (congrArg ((ambientAlgebra A).m n)
    (funext fun k ↦ embed_inclusion (X k) (Y k) (s k) (t k) (f k) (a k))).trans ?_
  exact A.toAInfinityAlgebra.tensorDGAlgebra_trivialGrading_m_apply
    (fun k ↦ homInclusion _ _ (a k)) (fun k ↦ extend R space (X k, s k) (Y k, t k) (f k))

private theorem on_elementary {n : ℕ} (s t : Fin n → AdditiveEnlargement.{u, w, z} R C)
    (x : ∀ i, homModule (R := R) (s i) (t i)) (U : Submodule R (Ambient.{u, v, w, z} R C))
    (h : ∀ (i j : Fin n → C) (f : ∀ k, (s k).obj (i k) →ₗ[R] (t k).obj (j k))
      (a : ∀ k, homModule (R := R) (i k) (j k)),
      A.m n (fun k ↦ homInclusion _ _ (a k)) ⊗ₜ[R]
        (List.ofFn fun k ↦ extend R space (s k, i k) (t k, j k) (f k)).prod ∈ U) :
    (ambientAlgebra A).m n (fun k ↦ embed (homInclusion (s k) (t k) (x k))) ∈ U := by
  let F := ((ambientAlgebra A).m n).compLinearMap fun k ↦ embed ∘ₗ homInclusion (s k) (t k)
  refine Submodule.span_le.mpr ?_ (F.map_mem_span_image_pi _
    (fun k ↦ mem_span_inclusion_tmul (s k) (t k) (x k)))
  rintro _ ⟨y, hy, rfl⟩
  choose i j f a ha using fun k ↦ hy k (Set.mem_univ _)
  rw [← funext ha]
  simp only [F, MultilinearMap.compLinearMap_apply, LinearMap.comp_apply]
  rw [ambient_m_inclusion]
  exact h i j f a

private theorem ambient_path {n : ℕ}
    (X : Fin (n + 2) → AdditiveEnlargement.{u, w, z} R C)
    (x : ∀ i : Fin (n + 1), homModule (R := R) (X i.rev.castSucc) (X i.rev.succ)) :
    (ambientAlgebra A).m (n + 1) (fun k ↦ embed (homInclusion _ _ (x k))) ∈
      LinearMap.range (embed ∘ₗ homInclusion (X 0) (X (Fin.last (n + 1)))) := by
  refine on_elementary A (fun k ↦ X k.rev.castSucc) (fun k ↦ X k.rev.succ) x _
    fun i j f a ↦ ?_
  by_cases h : ∀ k : Fin n, j k.succ = i k.castSucc
  · obtain ⟨b, hb⟩ := (A.isPathCompatible_m _).mem_range_homInclusion_of_chain
      i j a h rfl rfl
    obtain ⟨g, hg⟩ := exists_prod_extend_eq_extend R space (fun k ↦ (X k.rev.castSucc, i k))
      (fun k ↦ (X k.rev.succ, j k)) f
      (p := (X 0, i (Fin.last n))) (q := (X (Fin.last (n + 1)), j 0)) (by simp) (by simp)
    refine ⟨inclusion _ _ (i (Fin.last n)) (j 0) (g ⊗ₜ[R] b), ?_⟩
    rw [LinearMap.comp_apply]
    exact (embed_inclusion _ _ _ _ g b).trans
      (congrArg₂ (TensorProduct.tmul R) hb hg.symm)
  · obtain ⟨k, hk⟩ := not_forall.mp h
    rw [(A.isPathCompatible_m _).eq_zero_of_ne i j a k.castSucc k.succ rfl hk,
      TensorProduct.zero_tmul]
    exact Submodule.zero_mem _

private theorem ambient_zero {n : ℕ} (s t : Fin n → AdditiveEnlargement.{u, w, z} R C)
    (x : ∀ k, homModule (R := R) (s k) (t k)) (i j : Fin n)
    (hij : j.val = i.val + 1) (hne : t j ≠ s i) :
    (ambientAlgebra A).m n (fun k ↦ embed (homInclusion _ _ (x k))) = 0 := by
  refine (Submodule.mem_bot R).mp (on_elementary A s t x ⊥ fun p q f a ↦ ?_)
  rw [prod_extend_eq_zero_of_ne R space (fun k ↦ (s k, p k)) (fun k ↦ (t k, q k)) f i j hij
    (fun e ↦ hne (congrArg Prod.fst e)), TensorProduct.tmul_zero]
  exact Submodule.zero_mem _

private theorem closed (n : ℕ)
    (x : Fin n → TotalHom R (AdditiveEnlargement.{u, w, z} R C)) :
    (ambientAlgebra A).m n (fun k ↦ embed (x k)) ∈ LinearMap.range embed := by
  obtain _ | n := n
  · simp
  refine multilinearMap_apply_mem (f := ((ambientAlgebra A).m (n + 1)).compLinearMap
    (fun _ ↦ embed)) (fun X y ↦ ?_) (ambient_zero A) x
  exact LinearMap.range_comp_le_range _ _ (ambient_path A X y)

/-- The additive enlargement of an uncurved `A∞` category. The multiplicity maps compose in
degree zero, in Keller's order, with the original operation on the other tensor factor. -/
def _root_.TauCeti.AInfinityCategory.additiveEnlargement :
    AInfinityCategory R (AdditiveEnlargement.{u, w, z} R C) where
  toAInfinityAlgebra := (ambientAlgebra A).comap
    (totalGrading R (AdditiveEnlargement.{u, w, z} R C)) embed
    embed_injective (embed_degree A) (fun n _ ↦ closed A n)
  grading_eq := AInfinityAlgebra.comap_grading ..
  isPathCompatible_m_of_pos n hn := by
    obtain _ | n := n
    · contradiction
    constructor
    · intro X x
      obtain ⟨b, hb⟩ := ambient_path A X x
      exact ⟨b, embed_injective (hb.trans (AInfinityAlgebra.map_m_comap ..).symm)⟩
    · intro s t x i j hij hne
      apply embed_injective
      rw [AInfinityAlgebra.map_m_comap, map_zero]
      exact ambient_zero A s t x i j hij hne

end

end GradedLinearQuiver.AdditiveEnlargement

namespace AInfinityCategory

open GradedLinearQuiver.AdditiveEnlargement
open DirectSum.Block hiding inclusion

variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]
  (A : AInfinityCategory R C)

noncomputable section

/-- On elementary tensors along a composable string, every higher operation composes the
multiplicity maps and applies the original operation to the morphisms. Both strings are
indexed in reverse path order, with the target at position zero. -/
theorem additiveEnlargement_m_homInclusion_inclusion_tmul {n : ℕ}
    (X : Fin (n + 2) → AdditiveEnlargement.{u, w, z} R C)
    (i : Fin (n + 2) → C)
    (f : ∀ k : Fin (n + 1), (X k.succ).obj (i k.succ) →ₗ[R] (X k.castSucc).obj (i k.castSucc))
    (a : ∀ k : Fin (n + 1), homModule (R := R) (i k.succ) (i k.castSucc)) :
    A.additiveEnlargement.m (n + 1) (fun k ↦ homInclusion (X k.succ) (X k.castSucc)
      (inclusion _ _ _ _ (f k ⊗ₜ[R] a k))) =
    homInclusion (X (Fin.last (n + 1))) (X 0)
      (inclusion _ _ (i (Fin.last (n + 1))) (i 0)
        (LinearMap.compFin (fun k ↦ ↥((X k).obj (i k))) f ⊗ₜ[R]
          homProjection (i (Fin.last (n + 1))) (i 0)
            (A.m (n + 1) fun k ↦ homInclusion _ _ (a k)))) := by
  apply embed_injective
  rw [AInfinityCategory.additiveEnlargement, AInfinityAlgebra.map_m_comap]
  rw [ambient_m_inclusion, embed_inclusion]
  rw [prod_extend_eq_extend_compFin R space (fun k ↦ (X k, i k)) f,
    homInclusion_homProjection_of_mem_range]
  exact (A.isPathCompatible_m _).mem_range_homInclusion_of_chain
    (fun k ↦ i k.succ) (fun k ↦ i k.castSucc) a (fun _ ↦ rfl) rfl rfl

/-- If two consecutive components have different intermediate objects, the operation vanishes,
even when the surrounding multiplicity families agree. -/
theorem additiveEnlargement_m_homInclusion_inclusion_tmul_eq_zero_of_ne {n : ℕ}
    (X Y : Fin n → AdditiveEnlargement.{u, w, z} R C)
    (s t : Fin n → C)
    (f : ∀ k, (X k).obj (s k) →ₗ[R] (Y k).obj (t k))
    (a : ∀ k, homModule (R := R) (s k) (t k))
    (i j : Fin n) (hij : j.val = i.val + 1) (hne : t j ≠ s i) :
    A.additiveEnlargement.m n (fun k ↦ homInclusion (X k) (Y k)
      (inclusion _ _ (s k) (t k) (f k ⊗ₜ[R] a k))) = 0 := by
  apply embed_injective
  rw [AInfinityCategory.additiveEnlargement, AInfinityAlgebra.map_m_comap, map_zero]
  rw [ambient_m_inclusion]
  rw [(A.isPathCompatible_m n).eq_zero_of_ne s t a i j hij hne, TensorProduct.zero_tmul]

/-- Each input in a consecutive block comes from the corresponding Hom space along the chain
`X` and is spanned by tensors with multiplicity maps in the prescribed sets `S`. If every
composable choice of these maps has zero composite, the operation vanishes for arbitrary
inputs outside the block. -/
theorem additiveEnlargement_m_eq_zero_of_compFin_eq_zero {n d : ℕ} (p : ℕ)
    (hp : p + (d + 1) ≤ n) (X : Fin (d + 2) → AdditiveEnlargement.{u, w, z} R C)
    (S : ∀ k : Fin (d + 1), ∀ i j : C, Set ((X k.succ).obj i →ₗ[R] (X k.castSucc).obj j))
    (hS : ∀ (i : Fin (d + 2) → C)
      (f : ∀ k : Fin (d + 1), (X k.succ).obj (i k.succ) →ₗ[R] (X k.castSucc).obj (i k.castSucc)),
      (∀ k, f k ∈ S k (i k.succ) (i k.castSucc)) →
        LinearMap.compFin (fun k ↦ ↥((X k).obj (i k))) f = 0)
    (x : Fin n → TotalHom R (AdditiveEnlargement.{u, w, z} R C))
    (hx : ∀ k : Fin (d + 1), ∃ y ∈ Submodule.span R
      {t | ∃ (i j : C) (f : (X k.succ).obj i →ₗ[R] (X k.castSucc).obj j), f ∈ S k i j ∧
        ∃ a : homModule (R := R) i j, inclusion _ _ i j (f ⊗ₜ[R] a) = t},
      homInclusion (X k.succ) (X k.castSucc) y = x ((k.natAdd p).castLE hp)) :
    A.additiveEnlargement.m n x = 0 := by
  let U (k : Fin (d + 1)) : Set (EndSpace.{u, w, z} R C) :=
    {b | ∃ (i j : C) (f : (X k.succ).obj i →ₗ[R] (X k.castSucc).obj j), f ∈ S k i j ∧
      extend R space (X k.succ, i) (X k.castSucc, j) f = b}
  apply embed_injective
  rw [AInfinityCategory.additiveEnlargement, AInfinityAlgebra.map_m_comap, map_zero]
  unfold ambientAlgebra
  refine A.toAInfinityAlgebra.tensorDGAlgebra_trivialGrading_m_eq_zero_of_prod_eq_zero
    p hp U ?_ _ ?_
  · intro b hb
    choose s t f hf he using hb
    rw [← funext he]
    by_cases hst : Fin.tail t = Fin.init s
    · obtain ⟨i, rfl, rfl⟩ := Fin.exists_eq_tail_eq_init_of_tail_eq_init hst
      refine (prod_extend_eq_extend_compFin R space (fun k ↦ (X k, i k)) f).trans ?_
      rw [hS i f hf, map_zero]
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hst
      exact prod_extend_eq_zero_of_ne R space (fun k ↦ (X k.succ, s k))
        (fun k ↦ (X k.castSucc, t k)) f k.castSucc k.succ rfl (fun e ↦ hk (congrArg Prod.snd e))
  · intro k
    obtain ⟨y, hy, he⟩ := hx k
    rw [← he]
    refine (Submodule.image_span_subset (embed ∘ₗ homInclusion (X k.succ) (X k.castSucc))
      _ _).mpr ?_ ⟨y, hy, rfl⟩
    rintro _ ⟨i, j, f, hf, a, rfl⟩
    rw [LinearMap.comp_apply, embed_inclusion]
    exact Submodule.subset_span ⟨_, _, ⟨i, j, f, hf, rfl⟩, rfl⟩

variable (X Y Z : AdditiveEnlargement.{u, w, z} R C)

/-- The differential acts on the morphism factor alone. -/
@[simp]
theorem homDifferential_additiveEnlargement_inclusion_tmul {i j : C} (f : X.obj i →ₗ[R] Y.obj j)
    (a : homModule (R := R) i j) :
    A.additiveEnlargement.homDifferential X Y (inclusion X Y i j (f ⊗ₜ[R] a)) =
      inclusion X Y i j (f ⊗ₜ[R] A.homDifferential i j a) := by
  apply homInclusion_injective X Y
  apply embed_injective
  rw [AInfinityCategory.homInclusion_homDifferential, AInfinityAlgebra.differential_apply,
    AInfinityCategory.additiveEnlargement, AInfinityAlgebra.map_m_comap, embed_inclusion,
    AInfinityCategory.homInclusion_homDifferential, AInfinityAlgebra.differential_apply]
  simpa [Matrix.vec_single_eq_const, List.ofFn_succ] using
    ambient_m_inclusion A (n := 1) (fun _ ↦ X) (fun _ ↦ Y) (fun _ ↦ i) (fun _ ↦ j)
      (fun _ ↦ f) (fun _ ↦ a)

private theorem embed_comp {i j j' k : C} (g : Y.obj j' →ₗ[R] Z.obj k)
    (f : X.obj i →ₗ[R] Y.obj j) (b : homModule (R := R) j' k) (a : homModule (R := R) i j) :
    embed (homInclusion X Z (A.additiveEnlargement.comp X Y Z
      (inclusion Y Z j' k (g ⊗ₜ[R] b)) (inclusion X Y i j (f ⊗ₜ[R] a)))) =
    A.m 2 ![homInclusion j' k b, homInclusion i j a] ⊗ₜ[R]
      (extend R space (Y, j') (Z, k) g * extend R space (X, i) (Y, j) f) := by
  rw [AInfinityCategory.homInclusion_comp, AInfinityCategory.additiveEnlargement,
    AInfinityAlgebra.map_m_comap]
  have h := A.toAInfinityAlgebra.tensorDGAlgebra_trivialGrading_m_apply
    ![homInclusion j' k b, homInclusion i j a]
    ![extend R space (Y, j') (Z, k) g, extend R space (X, i) (Y, j) f]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  refine Eq.trans ?_ h
  apply congrArg ((ambientAlgebra A).m 2)
  funext r
  fin_cases r <;> exact embed_inclusion _ _ _ _ _ _

/-- Composition multiplies the multiplicity maps and composes the original morphisms. -/
@[simp]
theorem comp_additiveEnlargement_inclusion_tmul {i j k : C} (g : Y.obj j →ₗ[R] Z.obj k)
    (f : X.obj i →ₗ[R] Y.obj j) (b : homModule (R := R) j k) (a : homModule (R := R) i j) :
    A.additiveEnlargement.comp X Y Z
      (inclusion Y Z j k (g ⊗ₜ[R] b)) (inclusion X Y i j (f ⊗ₜ[R] a)) =
      inclusion X Z i k ((g ∘ₗ f) ⊗ₜ[R] A.comp i j k b a) := by
  apply homInclusion_injective X Z
  apply embed_injective
  rw [embed_comp, extend_mul_extend_same R space, embed_inclusion,
    AInfinityCategory.homInclusion_comp]

/-- Components with different intermediate indices have zero composite. -/
@[simp]
theorem comp_additiveEnlargement_inclusion_tmul_of_ne {i j j' k : C} (hne : j ≠ j')
    (g : Y.obj j' →ₗ[R] Z.obj k)
    (f : X.obj i →ₗ[R] Y.obj j) (b : homModule (R := R) j' k) (a : homModule (R := R) i j) :
    A.additiveEnlargement.comp X Y Z
      (inclusion Y Z j' k (g ⊗ₜ[R] b)) (inclusion X Y i j (f ⊗ₜ[R] a)) = 0 := by
  apply homInclusion_injective X Z
  apply embed_injective
  have hn : (Y, j) ≠ (Y, j') := fun h ↦ hne (Prod.mk.inj h).2
  rw [embed_comp, extend_mul_extend_of_ne R space hn, TensorProduct.tmul_zero, map_zero, map_zero]

end

end AInfinityCategory

namespace GradedLinearQuiver.AdditiveEnlargement.Filtration

variable {R : Type w} [CommRing R] {C : Type u} [GradedLinearQuiver.{u, v, w} R C]
  {X : AdditiveEnlargement.{u, w, z} R C} {N : ℕ} (F : Filtration X N)

/-- Let `F` be a filtration of length `N` on `X`. A nonempty consecutive block of at least
`N` inputs kills the operation if each is the image of an endomorphism of `X` spanned by
tensors with filtration-lowering multiplicity maps. The inputs elsewhere are arbitrary. -/
theorem m_eq_zero_of_mem_loweringComponent_block
    (A : AInfinityCategory R C) {n d : ℕ} (hd : N ≤ d + 1) (p : ℕ) (hp : p + (d + 1) ≤ n)
    (x : Fin n → TotalHom R (AdditiveEnlargement.{u, w, z} R C))
    (hx : ∀ k : Fin (d + 1), ∃ y : homModule (R := R) X X,
      (∀ i j, projection X X i j y ∈ F.loweringComponent i j) ∧
        homInclusion X X y = x ((k.natAdd p).castLE hp)) :
    A.additiveEnlargement.m n x = 0 := by
  refine A.additiveEnlargement_m_eq_zero_of_compFin_eq_zero p hp (fun _ ↦ X)
    (fun _ i j ↦ F.lowering i j) (F.compFin_eq_zero hd) x ?_
  intro k
  obtain ⟨y, hy, he⟩ := hx k
  exact ⟨y, (F.forall_projection_mem_loweringComponent_iff_mem_span y).mp hy, he⟩

/-- An operation on at least `N` endomorphisms vanishes if all their components lower
the same filtration of length `N`. -/
theorem m_eq_zero_of_mem_loweringComponent
    (A : AInfinityCategory R C) {n : ℕ} (hn : N ≤ n)
    (x : Fin n → homModule (R := R) X X)
    (hx : ∀ k i j, projection X X i j (x k) ∈ F.loweringComponent i j) :
    A.additiveEnlargement.m n (fun k ↦ homInclusion X X (x k)) = 0 := by
  obtain _ | n := n
  · simp
  exact F.m_eq_zero_of_mem_loweringComponent_block A hn 0 (by simp) _ fun _ ↦ ⟨_, hx _, rfl⟩

end GradedLinearQuiver.AdditiveEnlargement.Filtration

end TauCeti
