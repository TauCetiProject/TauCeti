/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.AInfinity.Basic
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.Algebra.Module.GradedModule.Trivial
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

/-- Multiplicity modules indexed by the objects of `C`. Over a field these are families of
vector spaces, or equivalently modules over the discrete linear category on `C`. -/
@[ext]
structure AdditiveEnlargement (R : Type w) [CommRing R] (C : Type u) where
  /-- The multiplicity of each object. -/
  obj : C → ModuleCat.{z} R

namespace AdditiveEnlargement

noncomputable section

variable {R : Type w} [CommRing R] {C : Type u}

variable [GradedLinearQuiver.{u, v, w} R C]

/-- The summand indexed by `(i,j)` of the morphisms from `X` to `Y`. -/
abbrev Component (X Y : AdditiveEnlargement.{u, w, z} R C) (p : C × C) :=
  (X.obj p.1 →ₗ[R] Y.obj p.2) ⊗[R] homModule (R := R) p.1 p.2

/-- The grading of a component is concentrated on its second factor. -/
def componentGrading (X Y : AdditiveEnlargement.{u, w, z} R C) (p : C × C) :
    InternalGrading R (Component X Y p) ℤ :=
  (InternalGrading.ofDecomposition (trivialGrading R (X.obj p.1 →ₗ[R] Y.obj p.2))).tensorProduct
    (grading (R := R) p.1 p.2)

/-- Morphisms are finite sums of tensor components, graded componentwise. -/
instance : GradedLinearQuiver R (AdditiveEnlargement.{u, w, z} R C) where
  homModule X Y := ModuleCat.of R (⨁ p, Component X Y p)
  grading X Y := InternalGrading.directSum (componentGrading X Y)

/-- The grading of a morphism is the direct sum of the component gradings. -/
theorem grading_eq (X Y : AdditiveEnlargement.{u, w, z} R C) :
    grading (R := R) X Y = InternalGrading.directSum (componentGrading X Y) := (rfl)

/-- Include a single component in the morphism module. -/
def inclusion (X Y : AdditiveEnlargement.{u, w, z} R C) (i j : C) :
    Component X Y (i, j) →ₗ[R] homModule (R := R) X Y :=
  letI := Classical.decEq C
  DirectSum.lof R _ (Component X Y) (i, j)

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
  rw [embed, homInclusion_eq_lof, DirectSum.toModule_lof, inclusion, DirectSum.toModule_lof]
  simp [embedComponent]

private def extract (X Y : AdditiveEnlargement.{u, w, z} R C) (i j : C) :
    (Ambient.{u, v, w, z} R C) →ₗ[R] Component X Y (i, j) :=
  (TensorProduct.comm R _ _).toLinearMap ∘ₗ
    TensorProduct.map (homProjection (R := R) i j) (restrict (X, i) (Y, j))

private theorem extract_embed (X Y : AdditiveEnlargement.{u, w, z} R C) (i j : C)
    (x : TotalHom R (AdditiveEnlargement.{u, w, z} R C)) :
    extract X Y i j (embed x) =
      DirectSum.component R _ (Component X Y) (i, j) (homProjection X Y x) := by
  classical
  induction x using totalHom_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | homInclusion U W a =>
    -- Expose the direct sum underlying the hom module for induction.
    change ⨁ p, Component U W p at a
    induction a using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | of p b =>
      obtain ⟨k, l⟩ := p
      -- Identify the direct-sum generator with the component inclusion.
      change extract X Y i j (embed (homInclusion U W (inclusion U W k l b))) =
        DirectSum.component R _ (Component X Y) (i, j)
          (homProjection X Y (homInclusion U W (inclusion U W k l b)))
      induction b using TensorProduct.inductionOn with
      | tmul f a =>
        rw [embed_inclusion]
        by_cases h : (U, W) = (X, Y)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          rw [homProjection_homInclusion]
          by_cases e : (k, l) = (i, j)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
            simp only [extract, LinearMap.comp_apply, TensorProduct.map_tmul,
              homProjection_homInclusion, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
              inclusion]
            erw [restrict_extend (U, k) (W, l) f, DirectSum.component.lof_self]
          · simp only [extract, LinearMap.comp_apply, TensorProduct.map_tmul,
              homProjection_homInclusion_of_ne e, TensorProduct.zero_tmul, map_zero, inclusion]
            erw [DirectSum.component.of, dite_eq_right e]
        · have e : ((U, k), (W, l)) ≠ ((X, i), (Y, j)) :=
            fun he ↦ h (congrArg
                (fun p : Slot.{u, w, z} R C × Slot.{u, w, z} R C ↦ (p.1.1, p.2.1)) he)
          simp [extract, homProjection_homInclusion_of_ne h, restrict_extend_ne e]
      | add x y hx hy => simp only [map_add, hx, hy]

private theorem embed_injective :
    Function.Injective (embed : TotalHom R (AdditiveEnlargement.{u, w, z} R C) →ₗ[R]
        Ambient.{u, v, w, z} R C) := by
  intro x y h
  refine totalHom_ext fun X Y ↦ DirectSum.ext_component R fun p ↦ ?_
  simpa only [extract_embed] using congrArg (extract X Y p.1 p.2) h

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

private theorem ambient_m {n : ℕ} (a : Fin n → TotalHom R C)
    (b : Fin n → EndSpace.{u, w, z} R C) :
    (ambientAlgebra A).m n (fun i ↦ a i ⊗ₜ[R] b i) =
      A.m n a ⊗ₜ[R] (List.ofFn b).prod := by
  let t : (EndSpace.{u, w, z} R C) → TotalHom R C →ₗ[R] Ambient.{u, v, w, z} R C :=
    fun y ↦ (TensorProduct.mk R _ _).flip y
  suffices h : ((ambientAlgebra A).m n).compLinearMap (fun i ↦ t (b i)) =
      (t (List.ofFn b).prod).compMultilinearMap (A.m n) from
    MultilinearMap.congr_fun h a
  refine MultilinearMap.ext_of_decomposition (𝒜 := fun _ ↦ A.grading.piece) fun x hx ↦ ?_
  -- Evaluate the two multilinear maps on homogeneous inputs.
  change (ambientAlgebra A).m n (fun i ↦ x i ⊗ₜ[R] b i) = A.m n x ⊗ₜ[R] (List.ofFn b).prod
  choose p hp using hx
  by_cases hn : n = 1
  · subst n
    simpa [ambientAlgebra, List.ofFn_succ, Matrix.vec_single_eq_const,
      show (fun _ : Fin 1 ↦ x 0) = x from funext fun i ↦ congrArg x (Subsingleton.elim 0 i),
      show (fun _ : Fin 1 ↦ x 0 ⊗ₜ[R] b 0) = (fun i ↦ x i ⊗ₜ[R] b i) from
        funext fun i ↦ by rw [Subsingleton.elim i 0]] using
      A.toAInfinityAlgebra.tensorDGAlgebra_m_one_apply
        (isDGAlgebra_zero (trivialGrading R (EndSpace.{u, w, z} R C))) (hp 0) (b 0)
  have h := A.toAInfinityAlgebra.tensorDGAlgebra_m_apply
    (isDGAlgebra_zero (trivialGrading R (EndSpace.{u, w, z} R C))) hn
    (fun i ↦ if hi : i < n then x ⟨i, hi⟩ else 0)
    (fun i ↦ if hi : i < n then b ⟨i, hi⟩ else 0)
    (fun i ↦ if hi : i < n then p ⟨i, hi⟩ else 0) (fun _ ↦ 0)
    (fun i hi ↦ by simpa [hi] using hp ⟨i, hi⟩) (by simp)
  simpa [ambientAlgebra, AInfinity.shuffleExp_def] using h

section

omit [GradedLinearQuiver R C]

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
    rw [List.ofFn_succ, List.prod_cons, hg]
    rfl

private theorem prod_extend_zero {n : ℕ} (s t : Fin n → Slot.{u, w, z} R C)
    (f : ∀ i, space (s i) →ₗ[R] space (t i))
    (i j : Fin n) (hij : j.val = i.val + 1) (hne : t j ≠ s i) :
    (List.ofFn fun k ↦ extend (s k) (t k) (f k)).prod = 0 := by
  have h : extend (s i) (t i) (f i) * extend (s j) (t j) (f j) = 0 := by
    apply LinearMap.ext
    intro x
    -- Expose the middle projection and inclusion in the endomorphism product.
    change inj (t i) (f i (pr (s i) (inj (t j) (f j (pr (s j) x))))) = 0
    rw [pr_inj_ne hne, map_zero, map_zero]
  rw [List.prod_ofFn_eq_take_mul_mul_drop _ hij.symm, h, mul_zero, zero_mul]

end

/-- Every morphism is a linear combination of elementary tensors in individual components. -/
theorem mem_span_inclusion_tmul (X Y : AdditiveEnlargement.{u, w, z} R C)
    (x : homModule (R := R) X Y) :
    x ∈ Submodule.span R {y | ∃ (i j : C) (f : X.obj i →ₗ[R] Y.obj j)
      (a : homModule (R := R) i j), inclusion X Y i j (f ⊗ₜ[R] a) = y} := by
  classical
  -- Expose the direct sum underlying the hom module for induction.
  change ⨁ p, Component X Y p at x
  induction x using DirectSum.induction_on with
  | zero => exact Submodule.zero_mem _
  | add _ _ h k => exact Submodule.add_mem _ h k
  | of p b =>
    obtain ⟨i, j⟩ := p
    -- Identify the generator before tensor induction.
    change inclusion X Y i j b ∈ _
    induction b using TensorProduct.inductionOn with
    | add _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
    | tmul f a => exact Submodule.subset_span ⟨i, j, f, a, rfl⟩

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
  erw [funext fun k ↦ embed_inclusion (s k) (t k) (i k) (j k) (f k) (a k), ambient_m]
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
    erw [embed_inclusion, hg, ← hb]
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

private theorem closed (n : ℕ) (hn : 0 < n)
    (x : Fin n → TotalHom R (AdditiveEnlargement.{u, w, z} R C)) :
    (ambientAlgebra A).m n (fun k ↦ embed (x k)) ∈ LinearMap.range embed := by
  obtain _ | n := n
  · contradiction
  refine multilinearMap_apply_mem (f := ((ambientAlgebra A).m (n + 1)).compLinearMap
    (fun _ ↦ embed)) (fun X y ↦ ?_) (ambient_zero A) x
  exact LinearMap.range_comp_le_range _ _ (ambient_path A X y)

/-- The additive enlargement of an uncurved `A∞` category. The multiplicity maps compose in
degree zero, in Keller's order, with the original operation on the other tensor factor. -/
def _root_.TauCeti.AInfinityCategory.additiveEnlargement :
    AInfinityCategory R (AdditiveEnlargement.{u, w, z} R C) where
  toAInfinityAlgebra := (ambientAlgebra A).comap
    (totalGrading R (AdditiveEnlargement.{u, w, z} R C)) embed
    embed_injective (embed_degree A) (closed A)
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

/-- Compose a string of linear maps in Keller's order, with the last input acting first. -/
def compose {n : ℕ} (X : Fin (n + 1) → ModuleCat.{z} R)
    (f : ∀ i : Fin n, X i.succ →ₗ[R] X i.castSucc) : X (Fin.last n) →ₗ[R] X 0 :=
  match n with
  | 0 => LinearMap.id
  | n + 1 => (f 0).comp (compose (n := n) (fun i ↦ X i.succ) (fun i ↦ f i.succ))

/-- The empty composite is the identity. -/
@[simp]
theorem compose_zero (X : Fin 1 → ModuleCat.{z} R)
    (f : ∀ i : Fin 0, X i.succ →ₗ[R] X i.castSucc) :
    compose X f = LinearMap.id := (rfl)

/-- Peel off the leftmost factor of a nonempty composite. -/
theorem compose_succ {n : ℕ} (X : Fin (n + 2) → ModuleCat.{z} R)
    (f : ∀ i : Fin (n + 1), X i.succ →ₗ[R] X i.castSucc) :
    compose X f = (f 0).comp (compose (n := n) (fun i ↦ X i.succ) (fun i ↦ f i.succ)) :=
  (rfl)

private theorem prod_extend_compose {n : ℕ} (X : Fin (n + 2) → Slot.{u, w, z} R C)
    (f : ∀ i : Fin (n + 1), space (X i.succ) →ₗ[R] space (X i.castSucc)) :
    (List.ofFn fun i ↦ extend (X i.succ) (X i.castSucc) (f i)).prod =
      extend (X (Fin.last (n + 1))) (X 0) (compose (fun k ↦ space (X k)) f) := by
  induction n with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    erw [ih (fun i ↦ X i.succ) (fun i ↦ f i.succ)]
    apply LinearMap.ext
    intro x
    -- Endomorphism multiplication is composition, with one intermediate projection.
    change inj (X 0) (f 0 (pr (X (Fin.succ 0)) (inj (X (Fin.succ 0))
      (compose (fun k : Fin (n + 2) ↦ space (X k.succ)) (fun k ↦ f k.succ)
        (pr (X (Fin.last (n + 2))) x))))) = _
    rw [pr_inj]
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
        (compose (fun k ↦ (X k).obj (i k)) f ⊗ₜ[R]
          homProjection (i (Fin.last (n + 1))) (i 0)
            (A.m (n + 1) fun k ↦ homInclusion _ _ (a k)))) := by
  apply embed_injective
  rw [AInfinityCategory.additiveEnlargement, AInfinityAlgebra.map_m_comap]
  erw [funext fun k : Fin (n + 1) ↦ embed_inclusion (X k.succ) (X k.castSucc)
    (i k.succ) (i k.castSucc) (f k) (a k), ambient_m, embed_inclusion]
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
  erw [funext fun k ↦ embed_inclusion (X k) (Y k) (s k) (t k) (f k) (a k), ambient_m]
  rw [(A.isPathCompatible_m n).eq_zero_of_ne s t a i j hij hne, TensorProduct.zero_tmul]

end

end AdditiveEnlargement

end TauCeti
