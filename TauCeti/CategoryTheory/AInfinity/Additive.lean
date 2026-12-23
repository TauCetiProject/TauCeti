/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.AInfinity.Basic
public import TauCeti.CategoryTheory.Graded.AdditiveEnlargement
public import TauCeti.LinearAlgebra.LinearMap.ComposeFin
import TauCeti.Algebra.Homology.AInfinity.Algebra.Map
import TauCeti.Algebra.Homology.AInfinity.Algebra.TensorProduct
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
are left to subsequent constructions. On elementary tensors, `m_inclusion` composes the linear
maps in Keller's order and tensors the composite with the original operation on the second
factors. At a mismatched intermediate object, `m_inclusion_eq_zero_of_ne` gives zero.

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

namespace AdditiveEnlargement

noncomputable section

variable {R : Type w} [CommRing R] {C : Type u}

variable [GradedLinearQuiver.{u, v, w} R C]

section

omit [GradedLinearQuiver R C]

private abbrev Slot (R : Type w) [CommRing R] (C : Type u) :=
  AdditiveEnlargement.{u, w, z} R C × C

private abbrev space (p : Slot.{u, w, z} R C) := p.1.obj p.2

private abbrev SumSpace (R : Type w) [CommRing R] (C : Type u) :=
  ⨁ p : Slot.{u, w, z} R C, space p

private abbrev EndSpace (R : Type w) [CommRing R] (C : Type u) :=
  Module.End R (SumSpace.{u, w, z} R C)

private def inj (p : Slot.{u, w, z} R C) : space p →ₗ[R] SumSpace.{u, w, z} R C :=
  letI := Classical.decEq (Slot.{u, w, z} R C)
  DirectSum.lof R _ (fun q ↦ space q) p

private def pr (p : Slot.{u, w, z} R C) : SumSpace.{u, w, z} R C →ₗ[R] space p :=
  DirectSum.component R _ (fun q ↦ space q) p

private theorem pr_inj (p : Slot.{u, w, z} R C) (x : space p) : pr p (inj p x) = x := by
  classical
  simp [pr, inj]

private theorem pr_inj_ne {p q : Slot.{u, w, z} R C} (h : p ≠ q) (x : space p) :
    pr q (inj p x) = 0 := by
  classical
  simp [pr, inj, DirectSum.component.of, h]

private def extend (p q : Slot.{u, w, z} R C) :
    (space p →ₗ[R] space q) →ₗ[R] EndSpace.{u, w, z} R C where
  toFun f := inj q ∘ₗ f ∘ₗ pr p
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def restrict (p q : Slot.{u, w, z} R C) :
    (EndSpace.{u, w, z} R C) →ₗ[R] (space p →ₗ[R] space q) where
  toFun f := pr q ∘ₗ f ∘ₗ inj p
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private theorem restrict_extend (p q : Slot.{u, w, z} R C) (f : space p →ₗ[R] space q) :
    restrict p q (extend p q f) = f := by
  ext x
  simp [restrict, extend, pr_inj]

private theorem restrict_extend_ne {p q p' q' : Slot.{u, w, z} R C} (h : (p, q) ≠ (p', q'))
    (f : space p →ₗ[R] space q) : restrict p' q' (extend p q f) = 0 := by
  ext x
  by_cases hp : p' = p
  · subst p'
    have hq : q ≠ q' := fun e ↦ h (by rw [e])
    simp [restrict, extend, pr_inj_ne hq]
  · simp [restrict, extend, pr_inj_ne hp]

end

private abbrev Ambient (R : Type w) [CommRing R] (C : Type u)
    [GradedLinearQuiver.{u, v, w} R C] := TotalHom R C ⊗[R] EndSpace.{u, w, z} R C

private def embedComponent (X Y : AdditiveEnlargement.{u, w, z} R C) (p : C × C) :
    Component X Y p →ₗ[R] Ambient.{u, v, w, z} R C :=
  TensorProduct.map (homInclusion (R := R) p.1 p.2) (extend (X, p.1) (Y, p.2)) ∘ₗ
    (TensorProduct.comm R _ _).toLinearMap

private def embed :
    TotalHom R (AdditiveEnlargement.{u, w, z} R C) →ₗ[R] Ambient.{u, v, w, z} R C := by
  classical
  exact DirectSum.toModule R _ _ fun p ↦ DirectSum.toModule R _ _ (embedComponent p.1 p.2)

private theorem embed_inclusion (X Y : AdditiveEnlargement.{u, w, z} R C) (i j : C)
    (f : X.obj i →ₗ[R] Y.obj j)
    (a : homModule (R := R) i j) :
    embed (homInclusion X Y (inclusion X Y i j (f ⊗ₜ[R] a))) =
      homInclusion i j a ⊗ₜ[R] extend (X, i) (Y, j) f := by
  classical
  rw [embed, homInclusion_eq_lof, DirectSum.toModule_lof, inclusion_eq_lof, DirectSum.toModule_lof]
  simp [embedComponent]

private def extract (X Y : AdditiveEnlargement.{u, w, z} R C) (i j : C) :
    (Ambient.{u, v, w, z} R C) →ₗ[R] Component X Y (i, j) :=
  (TensorProduct.comm R _ _).toLinearMap ∘ₗ
    TensorProduct.map (homProjection (R := R) i j) (restrict (X, i) (Y, j))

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
            -- The summand map has source and target expressed via the slot abbreviation.
            erw [restrict_extend (U, k) (W, l) f]
          · simp only [extract, LinearMap.comp_apply, TensorProduct.map_tmul,
              homProjection_homInclusion_of_ne e, TensorProduct.zero_tmul, map_zero,
              projection_inclusion_of_ne _ _ e]
        · have e : ((U, k), (W, l)) ≠ ((X, i), (Y, j)) :=
            fun he ↦ h (congrArg
                (fun p : Slot.{u, w, z} R C × Slot.{u, w, z} R C ↦ (p.1.1, p.2.1)) he)
          simp [extract, homProjection_homInclusion_of_ne h, restrict_extend_ne e]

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
    rw [embed, homInclusion_eq_lof, DirectSum.toModule_lof]
    rw [grading_eq, InternalGrading.directSum_piece] at hb
    refine InternalGrading.toModule_mem_of_mem_directSumPiece (componentGrading X Y)
      _ _ (p := p) (fun q c hc ↦ ?_) hb
    rw [componentGrading_def] at hc
    refine InternalGrading.tensorProduct_piece_le_of_add_eq _ _
      (C := (Submodule.comap (embedComponent X Y q) _)) ?_ hc
    intro r s hrs f hf a ha
    rw [InternalGrading.ofDecomposition_piece, mem_trivialGrading_iff] at hf
    rcases hf with rfl | rfl
    · rw [zero_add] at hrs
      subst s
      simp only [Submodule.mem_comap, embedComponent, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul, TensorProduct.map_tmul]
      simpa using InternalGrading.tmul_mem_tensorProduct (totalGrading R C)
        (InternalGrading.ofDecomposition (trivialGrading R (EndSpace.{u, w, z} R C)))
        ((homInclusion_mem_totalGrading_piece_iff _ _).mpr ha)
        (show extend (X, q.1) (Y, q.2) f ∈
          (InternalGrading.ofDecomposition (trivialGrading R (EndSpace.{u, w, z} R C))).piece 0 by
            simp [InternalGrading.ofDecomposition_piece])
    · simp
  exact ⟨fun h ↦ hh.mem_of_injective embed_injective (by simpa using h),
    fun h ↦ by simpa using hh.map_mem h⟩

private theorem ambient_m_inclusion {n : ℕ} (X Y : Fin n → AdditiveEnlargement.{u, w, z} R C)
    (s t : Fin n → C) (f : ∀ k, (X k).obj (s k) →ₗ[R] (Y k).obj (t k))
    (a : ∀ k, homModule (R := R) (s k) (t k)) :
    (ambientAlgebra A).m n (fun k ↦ embed (homInclusion (X k) (Y k)
      (inclusion _ _ (s k) (t k) (f k ⊗ₜ[R] a k)))) =
      A.m n (fun k ↦ homInclusion _ _ (a k)) ⊗ₜ[R]
        (List.ofFn fun k ↦ extend (X k, s k) (Y k, t k) (f k)).prod := by
  -- Unfold the slot modules when matching the component maps under the binder.
  erw [funext fun k ↦ embed_inclusion (X k) (Y k) (s k) (t k) (f k) (a k)]
  exact A.toAInfinityAlgebra.tensorDGAlgebra_trivial_m_apply
    (fun k ↦ homInclusion _ _ (a k)) (fun k ↦ extend (X k, s k) (Y k, t k) (f k))

section

omit [GradedLinearQuiver R C]

private theorem extend_mul_extend {p q q' r : Slot.{u, w, z} R C}
    (g : space q' →ₗ[R] space r) (f : space p →ₗ[R] space q) :
    extend q' r g * extend p q f = extend p r (g ∘ₗ pr q' ∘ₗ inj q ∘ₗ f) := by
  ext
  simp [extend]

private theorem extend_mul_extend_same {p q r : Slot.{u, w, z} R C}
    (g : space q →ₗ[R] space r) (f : space p →ₗ[R] space q) :
    extend q r g * extend p q f = extend p r (g ∘ₗ f) := by
  rw [extend_mul_extend]
  congr 1
  ext
  simp [pr_inj]

private theorem extend_mul_extend_of_ne {p q q' r : Slot.{u, w, z} R C}
    (h : q ≠ q') (g : space q' →ₗ[R] space r) (f : space p →ₗ[R] space q) :
    extend q' r g * extend p q f = 0 := by
  rw [extend_mul_extend]
  have hz : g ∘ₗ pr q' ∘ₗ inj q ∘ₗ f = 0 := by
    ext
    simp [pr_inj_ne h]
  rw [hz, map_zero]

private theorem prod_extend {n : ℕ} (s t : Fin (n + 1) → Slot.{u, w, z} R C)
    (f : ∀ i, space (s i) →ₗ[R] space (t i)) {p q : Slot.{u, w, z} R C}
    (hs : s (Fin.last n) = p) (ht : t 0 = q) :
    ∃ g, (List.ofFn fun i ↦ extend (s i) (t i) (f i)).prod =
      extend p q g := by
  subst p q
  induction n with
  | zero => exact ⟨f 0, by simp [List.ofFn_succ]⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih (fun i ↦ s i.succ) (fun i ↦ t i.succ) (fun i ↦ f i.succ)
    refine ⟨f 0 ∘ₗ pr (s 0) ∘ₗ inj (t (Fin.succ 0)) ∘ₗ g, ?_⟩
    rw [List.ofFn_succ, List.prod_cons, hg, extend_mul_extend]
    -- The successor of the last tail index is the last index of the whole string.
    rfl

private theorem prod_extend_zero {n : ℕ} (s t : Fin n → Slot.{u, w, z} R C)
    (f : ∀ i, space (s i) →ₗ[R] space (t i))
    (i j : Fin n) (hij : j.val = i.val + 1) (hne : t j ≠ s i) :
    (List.ofFn fun k ↦ extend (s k) (t k) (f k)).prod = 0 := by
  rw [List.prod_ofFn_eq_take_mul_mul_drop _ hij.symm, extend_mul_extend_of_ne hne,
    mul_zero, zero_mul]

end

private theorem on_elementary {n : ℕ} (s t : Fin n → AdditiveEnlargement.{u, w, z} R C)
    (x : ∀ i, homModule (R := R) (s i) (t i)) (U : Submodule R (Ambient.{u, v, w, z} R C))
    (h : ∀ (i j : Fin n → C) (f : ∀ k, (s k).obj (i k) →ₗ[R] (t k).obj (j k))
      (a : ∀ k, homModule (R := R) (i k) (j k)),
      A.m n (fun k ↦ homInclusion _ _ (a k)) ⊗ₜ[R]
        (List.ofFn fun k ↦ extend (s k, i k) (t k, j k) (f k)).prod ∈ U) :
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

private theorem ambient_path {n : ℕ} (X : Fin (n + 2) → AdditiveEnlargement.{u, w, z} R C)
    (x : ∀ i : Fin (n + 1), homModule (R := R) (X i.rev.castSucc) (X i.rev.succ)) :
    (ambientAlgebra A).m (n + 1) (fun k ↦ embed (homInclusion _ _ (x k))) ∈
      LinearMap.range (embed ∘ₗ homInclusion (X 0) (X (Fin.last (n + 1)))) := by
  refine on_elementary A (fun k ↦ X k.rev.castSucc) (fun k ↦ X k.rev.succ) x _
    fun i j f a ↦ ?_
  by_cases h : ∀ k : Fin n, j k.succ = i k.castSucc
  · obtain ⟨b, hb⟩ := (A.isPathCompatible_m _).mem_range_homInclusion_of_chain
      i j a h rfl rfl
    obtain ⟨g, hg⟩ := prod_extend (fun k ↦ (X k.rev.castSucc, i k))
      (fun k ↦ (X k.rev.succ, j k)) f
      (p := (X 0, i (Fin.last n))) (q := (X (Fin.last (n + 1)), j 0)) (by simp) (by simp)
    refine ⟨inclusion _ _ (i (Fin.last n)) (j 0) (g ⊗ₜ[R] b), ?_⟩
    rw [LinearMap.comp_apply]
    -- The endpoints of the reversed path reduce to the first and last slots.
    erw [embed_inclusion, hg, ← hb]
    -- Both sides now differ only by the coercion from a slot to its module.
    rfl
  · obtain ⟨k, hk⟩ := not_forall.mp h
    rw [(A.isPathCompatible_m _).eq_zero_of_ne i j a k.castSucc k.succ rfl hk,
      TensorProduct.zero_tmul]
    exact Submodule.zero_mem _

private theorem ambient_zero {n : ℕ} (s t : Fin n → AdditiveEnlargement.{u, w, z} R C)
    (x : ∀ k, homModule (R := R) (s k) (t k)) (i j : Fin n)
    (hij : j.val = i.val + 1) (hne : t j ≠ s i) :
    (ambientAlgebra A).m n (fun k ↦ embed (homInclusion _ _ (x k))) = 0 := by
  refine (Submodule.mem_bot R).mp (on_elementary A s t x ⊥ fun p q f a ↦ ?_)
  rw [prod_extend_zero (fun k ↦ (s k, p k)) (fun k ↦ (t k, q k)) f i j hij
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

section

omit [GradedLinearQuiver R C]

private theorem prod_extend_compose {n : ℕ} (X : Fin (n + 2) → Slot.{u, w, z} R C)
    (f : ∀ i : Fin (n + 1), space (X i.succ) →ₗ[R] space (X i.castSucc)) :
    (List.ofFn fun i ↦ extend (X i.succ) (X i.castSucc) (f i)).prod =
      extend (X (Fin.last (n + 1))) (X 0) (LinearMap.composeFin (fun k ↦ ↥(space (X k))) f) := by
  induction n with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    rw [LinearMap.composeFin_succ, LinearMap.composeFin_zero, LinearMap.comp_id]
    -- The sole map has source slot X (Fin.last 1) and target X 0 by reduction of
    -- succ and castSucc on Fin 1, with space coerced to its underlying module.
    rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    -- Identify the successor-indexed tail with the shifted family of slots.
    erw [ih (fun i ↦ X i.succ) (fun i ↦ f i.succ)]
    rw [extend_mul_extend_same, LinearMap.composeFin_succ (n := n + 1)]
    -- The tail ends at the same slot as the original string.
    rfl

end

/-- On elementary tensors along a composable string, every higher operation composes the
multiplicity maps and applies the original operation to the morphisms. Both strings are
indexed in reverse path order, with the target at position zero. -/
theorem m_inclusion {n : ℕ} (X : Fin (n + 2) → AdditiveEnlargement.{u, w, z} R C)
    (i : Fin (n + 2) → C)
    (f : ∀ k : Fin (n + 1), (X k.succ).obj (i k.succ) →ₗ[R] (X k.castSucc).obj (i k.castSucc))
    (a : ∀ k : Fin (n + 1), homModule (R := R) (i k.succ) (i k.castSucc)) :
    A.additiveEnlargement.m (n + 1) (fun k ↦ homInclusion (X k.succ) (X k.castSucc)
      (inclusion _ _ _ _ (f k ⊗ₜ[R] a k))) =
    homInclusion (X (Fin.last (n + 1))) (X 0)
      (inclusion _ _ (i (Fin.last (n + 1))) (i 0)
        (LinearMap.composeFin (fun k ↦ ↥((X k).obj (i k))) f ⊗ₜ[R]
          homProjection (i (Fin.last (n + 1))) (i 0)
            (A.m (n + 1) fun k ↦ homInclusion _ _ (a k)))) := by
  apply embed_injective
  rw [AInfinityCategory.additiveEnlargement, AInfinityAlgebra.map_m_comap]
  rw [ambient_m_inclusion, embed_inclusion]
  rw [prod_extend_compose (fun k ↦ (X k, i k)) f, homInclusion_homProjection_of_mem_range]
  exact (A.isPathCompatible_m _).mem_range_homInclusion_of_chain
    (fun k ↦ i k.succ) (fun k ↦ i k.castSucc) a (fun _ ↦ rfl) rfl rfl

/-- If two consecutive components have different intermediate objects, the operation vanishes,
even when the surrounding multiplicity families agree. -/
theorem m_inclusion_eq_zero_of_ne {n : ℕ} (X Y : Fin n → AdditiveEnlargement.{u, w, z} R C)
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

variable (X Y Z : AdditiveEnlargement.{u, w, z} R C)

/-- The differential acts on the morphism factor alone. -/
@[simp]
theorem homDifferential_inclusion {i j : C} (f : X.obj i →ₗ[R] Y.obj j)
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
      (extend (Y, j') (Z, k) g * extend (X, i) (Y, j) f) := by
  rw [AInfinityCategory.homInclusion_comp, AInfinityCategory.additiveEnlargement,
    AInfinityAlgebra.map_m_comap]
  have h := A.toAInfinityAlgebra.tensorDGAlgebra_trivial_m_apply
    ![homInclusion j' k b, homInclusion i j a] ![extend (Y, j') (Z, k) g, extend (X, i) (Y, j) f]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_succ] at h
  refine Eq.trans ?_ h
  apply congrArg ((ambientAlgebra A).m 2)
  funext r
  fin_cases r <;> exact embed_inclusion _ _ _ _ _ _

/-- Composition multiplies the multiplicity maps and composes the original morphisms. -/
@[simp]
theorem comp_inclusion {i j k : C} (g : Y.obj j →ₗ[R] Z.obj k)
    (f : X.obj i →ₗ[R] Y.obj j) (b : homModule (R := R) j k) (a : homModule (R := R) i j) :
    A.additiveEnlargement.comp X Y Z
      (inclusion Y Z j k (g ⊗ₜ[R] b)) (inclusion X Y i j (f ⊗ₜ[R] a)) =
      inclusion X Z i k ((g ∘ₗ f) ⊗ₜ[R] A.comp i j k b a) := by
  apply homInclusion_injective X Z
  apply embed_injective
  rw [embed_comp, extend_mul_extend_same, embed_inclusion, AInfinityCategory.homInclusion_comp]

/-- Components with different intermediate indices have zero composite. -/
@[simp]
theorem comp_inclusion_of_ne {i j j' k : C} (hne : j ≠ j') (g : Y.obj j' →ₗ[R] Z.obj k)
    (f : X.obj i →ₗ[R] Y.obj j) (b : homModule (R := R) j' k) (a : homModule (R := R) i j) :
    A.additiveEnlargement.comp X Y Z
      (inclusion Y Z j' k (g ⊗ₜ[R] b)) (inclusion X Y i j (f ⊗ₜ[R] a)) = 0 := by
  apply homInclusion_injective X Z
  apply embed_injective
  have hn : (Y, j) ≠ (Y, j') := fun h ↦ hne (Prod.mk.inj h).2
  rw [embed_comp, extend_mul_extend_of_ne hn, TensorProduct.tmul_zero, map_zero, map_zero]

end

end AdditiveEnlargement

end TauCeti
