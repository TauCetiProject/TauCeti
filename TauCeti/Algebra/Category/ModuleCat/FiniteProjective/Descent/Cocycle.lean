/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Descent.Gluing
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Additive cocycles and effective descent of extensions

Let `R` be a presheaf of commutative rings on a category `C` and `f i : X i ⟶ S` a family of
morphisms. An additive cocycle along `f` assigns to a pair of morphisms `u : Y ⟶ X i`,
`v : Y ⟶ X j` with the same composite to `S` an element `y u v` of `R(Y)`, naturally in `Y`, such
that `y u w = y u v + y v w`. It is a coboundary if `y u v = v^* z j - u^* z i` for a family of
elements `z i ∈ R(X i)`.

Assume that finite projective modules satisfy effective descent along `f` and that an
ideal of `R(S)` generating the unit ideal in every `R(X i)` is the unit ideal. Then each
additive cocycle is a coboundary (`IsSheafFor.splitsCocycles`). Descend the rank-two free modules
with unipotent transitions given by the cocycle. Unit-ideal detection makes the descended
projection onto `R(S)` surjective, so it splits. The sheaf condition `IsSheafFor R f` supplies
degree-zero exactness. No higher Čech exactness is assumed.

## Main definitions

* `TauCeti.finiteProjectiveOver.IsAddCocycle`: additive cocycles along `f` with values in `R`.
* `TauCeti.finiteProjectiveOver.SplitsCocycles`: every additive cocycle is a coboundary.

## Main statements

* `TauCeti.finiteProjectiveOver.SplitsCocycles.exists_eq_sub`: then additive cocycles with values in
  a finite projective module over `R(S)` are coboundaries.
* `TauCeti.finiteProjectiveOver.IsSheafFor.splitsCocycles`: effective descent and unit-ideal
  detection imply that every additive cocycle is a coboundary.

## References

* Adapted from the W2 drafts in `dadaurs/TauCeti`, directory `drafts/W2` at commit
  `1818de12c886526fc8e7164b51a314b9d85dab2b`.

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Theorem 4.1 and Corollary 4.4.
-/

public section

open CategoryTheory Bicategory Opposite
open CategoryTheory.Pseudofunctor (mapCompIso)
open CategoryTheory.Pseudofunctor.DescentData (objIsoApp objIsoApp_comm)

universe u v w t

namespace TauCeti.finiteProjectiveOver

variable {C : Type w} [Category.{v} C] {ι : Type t} {S : C} {X : ι → C}

/-- An additive cocycle along a family `f i : X i ⟶ S` with values in the presheaf of rings `R`. -/
structure IsAddCocycle (R : Cᵒᵖ ⥤ CommRingCat.{u}) (f : ∀ i, X i ⟶ S)
    (y : ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j), u ≫ f i = v ≫ f j → R.obj (op Y)) :
    Prop where
  comp ⦃Y Z : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (h : u ≫ f i = v ≫ f j) (g : Z ⟶ Y) :
    y (g ≫ u) (g ≫ v) (by simp [h]) = (R.map g.op).hom (y u v h)
  add ⦃Y : C⦄ ⦃i j k : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (w : Y ⟶ X k) (h : u ≫ f i = v ≫ f j)
    (h' : v ≫ f j = w ≫ f k) : y u w (h.trans h') = y u v h + y v w h'

/-- Every additive cocycle along the family `f` with values in `R` is a coboundary. -/
-- The body is exposed so that the condition can be used as an existence statement.
@[expose]
def SplitsCocycles (R : Cᵒᵖ ⥤ CommRingCat.{u}) (f : ∀ i, X i ⟶ S) : Prop :=
  ∀ y : ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j), u ≫ f i = v ≫ f j → R.obj (op Y),
    IsAddCocycle R f y → ∃ z : ∀ i, R.obj (op (X i)), ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i)
      (v : Y ⟶ X j) (h : u ≫ f i = v ≫ f j),
        y u v h = (R.map v.op).hom (z j) - (R.map u.op).hom (z i)

variable {R : Cᵒᵖ ⥤ CommRingCat.{u}} {f : ∀ i, X i ⟶ S}

private theorem eq_sub_of_coordinates {A A' B M M' N κ : Type*} [Semiring A] [Semiring A']
    [Ring B] [AddCommMonoid M] [AddCommMonoid M'] [AddCommGroup N] [Module A M] [Module A' M']
    [Module B N] [Fintype κ] {σ : A →+* B} {σ' : A' →+* B} (φ : M →ₛₗ[σ] N) (φ' : M' →ₛₗ[σ'] N)
    {c : κ → A} {c' : κ → A'} {d : κ → B} {m : κ → M} {m' : κ → M'} {n : κ → N} {y : N}
    {x : M} {x' : M'} (hx : x = ∑ a, c a • m a) (hx' : x' = ∑ a, c' a • m' a)
    (hy : ∑ a, d a • n a = y) (hd : ∀ a, d a = σ' (c' a) - σ (c a)) (h : ∀ a, φ (m a) = n a)
    (h' : ∀ a, φ' (m' a) = n a) : y = φ' x' - φ x := by
  subst hx hx'
  simp only [map_sum, LinearMap.map_smulₛₗ, h, h', ← hy, hd, sub_smul, Finset.sum_sub_distrib]

/-- If additive cocycles with values in `R` are coboundaries, then so are additive cocycles with
values in the restrictions of a finite projective module `N` over `S`. -/
theorem SplitsCocycles.exists_eq_sub (h : SplitsCocycles R f) (N : Fiber R S)
    (y : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j), u ≫ f i = q → v ≫ f j = q →
      carrier (pullbackObj q N))
    (hnat : ∀ ⦃Y Z : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
      (hv : v ≫ f j = q) (g : Z ⟶ Y), y (g ≫ q) (g ≫ u) (g ≫ v) (by simp [hu]) (by simp [hv]) =
        restrict q g (g ≫ q) rfl N (y q u v hu hv))
    (hadd : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j k : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (w : Y ⟶ X k)
      (hu : u ≫ f i = q) (hv : v ≫ f j = q) (hw : w ≫ f k = q),
      y q u w hu hw = y q u v hu hv + y q v w hv hw) :
    ∃ z : ∀ i, carrier (pullbackObj (f i) N),
      ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (hu : u ≫ f i = q)
        (hv : v ≫ f j = q),
      y q u v hu hv = restrict (f j) v q hv N (z j) - restrict (f i) u q hu N (z i) := by
  obtain ⟨n, e, l, -, hl⟩ := exists_dualBasis N
  have hq (a : Fin n) {Y : C} {q q' : Y ⟶ S} (h : q = q') {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j)
      (hu : u ≫ f i = q) (hv : v ≫ f j = q) :
      functional q (l a) (y q u v hu hv) =
        functional q' (l a) (y q' u v (hu.trans h) (hv.trans h)) := by
    subst h
    rfl
  -- The coordinates of `y` are additive cocycles.
  have hz (a : Fin n) := h (fun Y i j u v h ↦ functional (u ≫ f i) (l a) (y _ u v rfl h.symm))
    { comp Y Z i j u v h g := by
        rw [← functional_restrict (u ≫ f i) g (g ≫ u ≫ f i) rfl, ← hnat]
        exact hq a (Category.assoc _ _ _) _ _ _ _
      add Y i j k u v w h h' := by
        rw [hadd _ u v w rfl h.symm (h.trans h').symm, map_add]
        exact congrArg _ (hq a h _ _ _ _) }
  choose z hz using hz
  choose z' hz' using fun i ↦ (⟨_, rfl⟩ : ∃ m, m = ∑ a, z a i • oneTmul (f i) N (e a))
  refine ⟨z', fun Y q i j u v hu hv ↦ ?_⟩
  subst hu
  exact eq_sub_of_coordinates _ _ (hz' i) (hz' j) (hl _ _) (fun a ↦ hz a u v hv.symm)
    (fun a ↦ restrict_oneTmul _ _ _ _ _ _) fun a ↦ restrict_oneTmul _ _ _ _ _ _

/-! ### Descent data twisted by a cocycle -/

section Twist

variable {N : Fiber R S} (e : carrier N) (l : carrier N →ₗ[R.obj (op S)] R.obj (op S))
  {y : ∀ ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j), u ≫ f i = v ≫ f j → R.obj (op Y)}

/-- The semilinear map `x ↦ 1 ⊗ x + c l(x) ⊗ e`. -/
private noncomputable def twistMap {Y : C} (q : Y ⟶ S) {j : ι} (v : Y ⟶ X j) (hv : v ≫ f j = q)
    (c : R.obj (op Y)) :
    carrier N →ₛₗ[(R.map q.op).hom] carrier (pullbackObj v (pullbackObj (f j) N)) where
  toFun x := oneTmul v _ (oneTmul (f j) N x) +
    (c * (R.map q.op).hom (l x)) • oneTmul v _ (oneTmul (f j) N e)
  map_add' x x' := by simp only [map_add, mul_add, add_smul]; abel
  map_smul' a x := by
    rw [(oneTmul (f j) N).map_smulₛₗ, (oneTmul v _).map_smulₛₗ, Functor.map_map_apply_op R hv,
      map_smul,
      smul_eq_mul, map_mul, smul_add, smul_smul, mul_left_comm]

/-- The transition morphism `1 + c (e ⊗ l)` between the restrictions of `N`. -/
private noncomputable def twistHom {Y : C} (q : Y ⟶ S) {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j)
    (hu : u ≫ f i = q) (hv : v ≫ f j = q) (c : R.obj (op Y)) :
    pullbackObj u (pullbackObj (f i) N) ⟶ pullbackObj v (pullbackObj (f j) N) :=
  (mapCompIso (finiteProjectiveOver R) (f i) u q hu N).inv ≫ desc (twistMap e l q v hv c)

private theorem linearMap_twistHom {Y : C} (q : Y ⟶ S) {i j : ι} (u : Y ⟶ X i) (v : Y ⟶ X j)
    (hu : u ≫ f i = q) (hv : v ≫ f j = q) (c : R.obj (op Y)) (x : carrier N) :
    linearMap (twistHom e l q u v hu hv c) (oneTmul u _ (oneTmul (f i) N x)) =
      oneTmul v _ (oneTmul (f j) N x) +
        (c * (R.map q.op).hom (l x)) • oneTmul v _ (oneTmul (f j) N e) := by
  rw [twistHom, linearMap_comp_apply, ← restrict_apply, restrict_oneTmul, linearMap_desc_oneTmul]
  rfl

private theorem linearMap_twistHom_oneTmul {Y : C} (q : Y ⟶ S) {i j : ι} (u : Y ⟶ X i)
    (v : Y ⟶ X j) (hu : u ≫ f i = q) (hv : v ≫ f j = q) (c : R.obj (op Y)) (t) :
    linearMap (twistHom e l q u v hu hv c) (oneTmul u _ t) =
      linearMap (mapCompIso (finiteProjectiveOver R) (f j) v q hv N).hom
        (restrict (f i) u q hu N t +
          (c * functional q l (restrict (f i) u q hu N t)) • oneTmul q N e) := by
  let G : carrier (pullbackObj q N) →ₗ[R.obj (op Y)] carrier (pullbackObj q N) :=
    LinearMap.id + c • (functional q l).smulRight (oneTmul q N e)
  have hG (z) : G z = z + (c * functional q l z) • oneTmul q N e := by simp [G, mul_smul]
  rw [← hG]
  refine comp_ext (oneTmul u _) (linearMap (twistHom e l q u v hu hv c)) (restrict (f i) u q hu N)
    (linearMap (mapCompIso (finiteProjectiveOver R) (f j) v q hv N).hom ∘ₗ G) rfl (fun x ↦ ?_) t
  rw [linearMap_twistHom, LinearMap.comp_apply, hG, restrict_oneTmul, functional_oneTmul, map_add,
    map_smul, linearMap_mapCompIso_hom_oneTmul, linearMap_mapCompIso_hom_oneTmul]

/-- The descent datum on the restrictions of `N` with transition morphisms `1 + y u v (e ⊗ l)`, for
an additive cocycle `y`, a vector `e` and a functional `l` with `l e = 0`. -/
private noncomputable def twist (hle : l e = 0) (hy : IsAddCocycle R f y) :
    (finiteProjectiveOver R).DescentData f where
  obj i := pullbackObj (f i) N
  hom Y q i j u v hu hv := twistHom e l q u v hu hv (y u v (hu.trans hv.symm))
  pullHom_hom Y' Y g q q' hq i j u v hu hv gu gv hgu hgv := by
    subst hq hgu hgv
    refine hom_ext_pullbackObj fun x ↦ ?_
    rw [← restrict_oneTmul u g _ rfl, linearMap_pullHom, linearMap_twistHom, restrict_oneTmul,
      linearMap_twistHom, hy.comp, map_add, (restrict v g _ rfl _).map_smulₛₗ, restrict_oneTmul,
      restrict_oneTmul, map_mul, Functor.map_map_apply_op R rfl]
  hom_self Y q i u hu := by
    refine hom_ext_pullbackObj fun x ↦ ?_
    have h0 : y u u rfl = 0 := by simpa using hy.add u u u rfl rfl
    rw [linearMap_twistHom, h0, zero_mul, zero_smul, add_zero, linearMap_id_apply]
  hom_comp Y q i j k u v w hu hv hw := by
    refine hom_ext_pullbackObj fun x ↦ ?_
    rw [linearMap_comp_apply, linearMap_twistHom, linearMap_twistHom, map_add, map_smul,
      linearMap_twistHom, linearMap_twistHom, hle, map_zero, mul_zero, zero_smul, add_zero,
      hy.add u v w (hu.trans hv.symm) (hv.trans hw.symm), add_mul, add_smul]
    abel

/-- An element `x` of an object `E` which descends the twisted datum has components `m i` in the
restrictions of `N`, and they satisfy `v^* m j = u^* m i + y u v l(u^* m i) e`. -/
private theorem restrict_eq_of_twistHom {E : Fiber R S} {e : carrier N}
    {l : carrier N →ₗ[R.obj (op S)] R.obj (op S)}
    {α : ∀ i, pullbackObj (f i) E ⟶ pullbackObj (f i) N} {Y : C} {q : Y ⟶ S} {i j : ι}
    {u : Y ⟶ X i} {v : Y ⟶ X j} {hu : u ≫ f i = q} {hv : v ≫ f j = q} {c : R.obj (op Y)}
    (h : pullbackMap u (α i) ≫ twistHom e l q u v hu hv c =
      ((mapCompIso (finiteProjectiveOver R) (f i) u q hu E).inv ≫
        (mapCompIso (finiteProjectiveOver R) (f j) v q hv E).hom) ≫ pullbackMap v (α j))
    (x : carrier E) :
    restrict (f j) v q hv N (linearMap (α j) (oneTmul (f j) E x)) =
      restrict (f i) u q hu N (linearMap (α i) (oneTmul (f i) E x)) +
        (c * functional q l (restrict (f i) u q hu N (linearMap (α i) (oneTmul (f i) E x)))) •
          oneTmul q N e := by
  have h1 := congrArg (fun k ↦ linearMap k (oneTmul u _ (oneTmul (f i) E x))) h
  beta_reduce at h1
  rw [linearMap_comp_apply, linearMap_map_oneTmul, linearMap_comp_apply,
    linearMap_mapCompIso_inv_hom_oneTmul, linearMap_map_oneTmul, linearMap_twistHom_oneTmul,
    ← linearMap_mapCompIso_hom_restrict (f j) v q hv] at h1
  exact (linearMap_injective_of_isIso _ h1).symm

end Twist

/-- Let `m i` be linear functionals on the restrictions of `E` which take the value `1`, and which
are the restrictions of a function `a` on `E`. If ideals of `R(S)` can be tested on the family, then
there is an element of `E` at which all `m i` have the value `1`. -/
private theorem exists_forall_apply_oneTmul_eq_one {E : Fiber R S}
    (hI : ∀ I : Ideal (R.obj (op S)), (∀ i, I.map (R.map (f i).op).hom = ⊤) → I = ⊤)
    (m : ∀ i, carrier (pullbackObj (f i) E) →ₗ[R.obj (op (X i))] R.obj (op (X i)))
    {a : carrier E → R.obj (op S)} (ha : ∀ x i, (R.map (f i).op).hom (a x) = m i (oneTmul _ E x))
    (hm : ∀ i, ∃ w, m i w = 1) : ∃ x, ∀ i, m i (oneTmul (f i) E x) = 1 := by
  let I : Ideal (R.obj (op S)) := Ideal.span (Set.range a)
  have hI' (i : ι) : I.map (R.map (f i).op).hom = ⊤ := by
    obtain ⟨n, x, l, -, hx⟩ := exists_dualBasis E
    obtain ⟨w, hw⟩ := hm i
    refine (Ideal.eq_top_iff_one _).mpr ?_
    rw [← hw, ← hx (f i) w, map_sum]
    refine sum_mem fun b _ ↦ ?_
    rw [map_smul, ← ha, smul_eq_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨_, rfl⟩))
  have key (b) (hb : b ∈ I) : ∃ x, ∀ i, (R.map (f i).op).hom b = m i (oneTmul (f i) E x) := by
    induction hb using Submodule.span_induction with
    | mem b hb => obtain ⟨x, rfl⟩ := hb; exact ⟨x, ha x⟩
    | zero => exact ⟨0, fun i ↦ by simp⟩
    | add b b' _ _ hb hb' =>
      obtain ⟨x, hx⟩ := hb
      obtain ⟨x', hx'⟩ := hb'
      exact ⟨x + x', fun i ↦ by simp only [map_add, hx, hx']⟩
    | smul c b _ hb =>
      obtain ⟨x, hx⟩ := hb
      exact ⟨c • x, fun i ↦ by
        rw [smul_eq_mul, map_mul, hx, (oneTmul (f i) E).map_smulₛₗ, map_smul, smul_eq_mul]⟩
  obtain ⟨x, hx⟩ := key 1 (hI I hI' ▸ Submodule.mem_top)
  exact ⟨x, fun i ↦ by rw [← hx, map_one]⟩

/-- **Effective descent splits additive cocycles.** Suppose that `R` satisfies the sheaf condition
for the family `f`, that descent of finite projective modules over `R` along `f` is effective, and
that an ideal of `R(S)` which generates the unit ideal of every `R(X i)` is the unit ideal. Then
every additive cocycle along `f` with values in `R` is a coboundary.

The hypothesis on ideals cannot be omitted. For the covering of the punctured affine plane by the
two basic opens `D(x)` and `D(y)`, and `S` the affine plane, the other hypotheses hold, but the
first cohomology of the punctured plane does not vanish. -/
theorem IsSheafFor.splitsCocycles (h : IsSheafFor R f)
    [((finiteProjectiveOver R).toDescentData f).EssSurj]
    (hI : ∀ I : Ideal (R.obj (op S)), (∀ i, I.map (R.map (f i).op).hom = ⊤) → I = ⊤) :
    SplitsCocycles R f := by
  intro y hy
  let m := ofModuleEquiv S R (R.obj (op S) × R.obj (op S))
  let l₀ := LinearMap.fst _ _ _ ∘ₗ m.toLinearMap
  let l := LinearMap.snd _ _ _ ∘ₗ m.toLinearMap
  have hle : l (m.symm (1, 0)) = 0 := by simp [l]
  have hl₀e : l₀ (m.symm (1, 0)) = 1 := by simp [l₀]
  have hl : l (m.symm (0, 1)) = 1 := by simp [l]
  obtain ⟨E, ⟨φ⟩⟩ := Functor.EssSurj.mem_essImage (F := (finiteProjectiveOver R).toDescentData f)
    (twist (m.symm (1, 0)) l hle hy)
  let α (i : ι) : pullbackObj (f i) E ≅ pullbackObj (f i) _ := objIsoApp φ i
  have ht (x) ⦃Y : C⦄ ⦃i j : ι⦄ (u : Y ⟶ X i) (v : Y ⟶ X j) (huv : u ≫ f i = v ≫ f j) :=
    restrict_eq_of_twistHom (α := fun i ↦ (α i).hom) (objIsoApp_comm φ _ u v rfl huv.symm) x
  -- The functional `l` is invariant under the twisted transition maps, so it descends to `E`.
  choose a ha _ using fun x ↦ h
    (fun i ↦ functional (f i) l (linearMap (α i).hom (oneTmul (f i) E x))) fun Y i j u v huv ↦ by
      have := congrArg (functional _ l) (ht x u v huv)
      rw [map_add, map_smul, functional_oneTmul, hle, map_zero, smul_zero, add_zero,
        functional_restrict, functional_restrict] at this
      exact this.symm
  -- An element `x` of `E` with `l x = 1` splits the extension, and `z i` is its first coordinate.
  obtain ⟨x, hx⟩ := exists_forall_apply_oneTmul_eq_one hI
    (fun i ↦ functional (f i) l ∘ₗ linearMap (α i).hom) ha fun i ↦
      ⟨linearMap (α i).inv (oneTmul (f i) _ (m.symm (0, 1))), by
        rw [LinearMap.comp_apply, ← linearMap_comp_apply, Iso.inv_hom_id, linearMap_id_apply,
          functional_oneTmul, hl, map_one]⟩
  refine ⟨fun i ↦ functional (f i) l₀ (linearMap (α i).hom (oneTmul (f i) E x)),
    fun Y i j u v huv ↦ ?_⟩
  have := congrArg (functional _ l₀) (ht x u v huv)
  have hx' := hx i
  rw [LinearMap.comp_apply] at hx'
  rw [map_add, map_smul, functional_oneTmul, hl₀e, map_one, functional_restrict,
    functional_restrict, functional_restrict, hx', map_one, mul_one, smul_eq_mul, mul_one] at this
  rw [this, add_sub_cancel_left]

end TauCeti.finiteProjectiveOver
