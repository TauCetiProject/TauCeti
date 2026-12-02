/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Presentable.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.CountablyPresented
public import TauCeti.CategoryTheory.Preadditive.ModCat.FiniteFree
public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Basic
public import TauCeti.SetTheory.Cardinal.AlephOne

import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Data.Set.FiniteExhaustion
import TauCeti.CategoryTheory.Preadditive.ModCat.Evaluation
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Factorization
import TauCeti.CategoryTheory.Preadditive.ModCat.Telescope
import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Projective dimension of countably presented flat modules

Every countably presented flat module over a preadditive category is a retract of a sequential
colimit of finite free modules (`Flat.exists_retract_colimit_isFiniteFree`), constructed
recursively using finite-free factorization (`Flat.exists_factorization_of_comp_eq_zero`) to
absorb each finite batch of generators and kill each finite batch of relations along the chain.
Since the telescope short exact sequence (`TauCeti.ModCat.shortExact_telescopeShortComplex`)
presents any sequential colimit of projectives by projective coproducts, any countably presented
flat module has projective dimension at most `1`
(`TauCeti.ModCat.Flat.hasProjectiveDimensionLE_one_of_cokernel`).

Over an essentially small preadditive category, combining this with
`TauCeti.ModCat.isCardinalPresentable_aleph_one_iff` yields Jensen's lemma: every `ℵ₁`-presentable
flat module has projective dimension at most `1` (`Flat.hasProjectiveDimensionLE_one`).

## References

* C. U. Jensen, *On homological dimensions of rings with countably generated ideals*,
  Math. Scand. 18 (1966), 97–105, Lemma 2, pp. 98–100.
* B. L. Osofsky, *Upper bounds on homological dimensions*,
  Nagoya Math. J. 32 (1968), 315–322, §1, Lemma 1.2, p. 316.
-/

public section

universe v u

open CategoryTheory Category Limits

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] Cardinal.fact_isRegular_aleph_one

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

section CountableFlatRetract

variable {ι κ : Type} [Countable ι] [Countable κ] {Y : κ → C} {Z : ι → C}
  {f : (∐ fun j ↦ (yoneda C).obj (Y j)) ⟶ ∐ fun i ↦ (yoneda C).obj (Z i)}

private structure Exhaustion (Y : κ → C) (Z : ι → C)
    (f : (∐ fun j ↦ (yoneda C).obj (Y j)) ⟶ ∐ fun i ↦ (yoneda C).obj (Z i)) where
  S : ℕ → Finset ι
  T : ℕ → Finset κ
  monoS : Monotone S
  monoT : Monotone T
  covS : ∀ i, ∃ n, i ∈ S n
  covT : ∀ k, ∃ n, k ∈ T n
  fn : ∀ n, (∐ fun k : T n ↦ (yoneda C).obj (Y k.val)) ⟶ ∐ fun i : S n ↦ (yoneda C).obj (Z i.val)
  fn_comp : ∀ n, fn n ≫ Sigma.map' (Subtype.val : S n → ι) (fun _ ↦ 𝟙 _) =
    Sigma.map' (Subtype.val : T n → κ) (fun _ ↦ 𝟙 _) ≫ f

private noncomputable def mkExhaustion : Exhaustion Y Z f := by
  classical
  let Kι := (Set.countable_univ (α := ι)).finiteExhaustion
  let Kκ := (Set.countable_univ (α := κ)).finiteExhaustion
  let S₀ (n : ℕ) : Finset ι := (Kι.finite n).toFinset
  let T (n : ℕ) : Finset κ := (Kκ.finite n).toFinset
  have hS₀ : Monotone S₀ := fun m n hmn i hi ↦
    (Kι.finite n).mem_toFinset.2 (Kι.mono hmn ((Kι.finite m).mem_toFinset.1 hi))
  have hT : Monotone T := fun m n hmn k hk ↦
    (Kκ.finite n).mem_toFinset.2 (Kκ.mono hmn ((Kκ.finite m).mem_toFinset.1 hk))
  have hS₀_cov (i : ι) : ∃ n, i ∈ S₀ n := by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (Kι.iUnion_eq.symm ▸ Set.mem_univ i)
    exact ⟨n, (Kι.finite n).mem_toFinset.2 hn⟩
  have hT_cov (k : κ) : ∃ n, k ∈ T n := by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (Kκ.iUnion_eq.symm ▸ Set.mem_univ k)
    exact ⟨n, (Kκ.finite n).mem_toFinset.2 hn⟩
  have hfac (k : κ) :=
    exists_factorization_through_finiteSubcoproduct_of_isFinitelyGeneratedFunctor
      (fun i : ι ↦ (yoneda C).obj (Z i)) (isFinitelyGeneratedFunctor_preadditiveYoneda_obj (Y k))
      (Sigma.ι (fun j : κ ↦ (yoneda C).obj (Y j)) k ≫ f)
  let U (k : κ) : Finset ι := (hfac k).choose
  let g (k : κ) := (hfac k).choose_spec.choose
  have hg (k : κ) := (hfac k).choose_spec.choose_spec
  let S (n : ℕ) : Finset ι := S₀ n ∪ (T n).biUnion U
  have hS : Monotone S := fun m n hmn ↦
    Finset.union_subset_union (hS₀ hmn) (Finset.biUnion_subset_biUnion_of_subset_left U (hT hmn))
  have hS_cov (i : ι) : ∃ n, i ∈ S n := by
    obtain ⟨n, hn⟩ := hS₀_cov i
    exact ⟨n, Finset.mem_union_left _ hn⟩
  let fn (n : ℕ) :
      (∐ fun k : T n ↦ (yoneda C).obj (Y k.val)) ⟶ ∐ fun i : S n ↦ (yoneda C).obj (Z i.val) :=
    Sigma.desc fun k ↦ g k.val ≫ Sigma.map'
      (fun i : U k.val ↦ ⟨i.val,
        Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨k.val, k.property, i.property⟩)⟩)
      (fun _ ↦ 𝟙 _)
  refine ⟨S, T, hS, hT, hS_cov, hT_cov, fn, fun n ↦ Sigma.hom_ext _ _ fun k ↦ ?_⟩
  rw [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.map'_comp_map', Sigma.ι_comp_map'_assoc,
    Category.id_comp]
  exact hg k.val

private noncomputable abbrev Exhaustion.G (E : Exhaustion Y Z f) (n : ℕ) : ModCat.{v} C :=
  ∐ fun i : E.S n ↦ (yoneda C).obj (Z i.val)

private noncomputable abbrev Exhaustion.R (E : Exhaustion Y Z f) (n : ℕ) : ModCat.{v} C :=
  ∐ fun k : E.T n ↦ (yoneda C).obj (Y k.val)

private noncomputable def Exhaustion.j (E : Exhaustion Y Z f) (n : ℕ) :
    E.G n ⟶ ∐ fun i : ι ↦ (yoneda C).obj (Z i) :=
  Sigma.map' (Subtype.val : E.S n → ι) (fun _ ↦ 𝟙 _)

private noncomputable def Exhaustion.inc (E : Exhaustion Y Z f) {m n : ℕ} (h : m ≤ n) :
    E.G m ⟶ E.G n :=
  Sigma.map' (fun i : E.S m ↦ ⟨i.val, E.monoS h i.property⟩) (fun _ ↦ 𝟙 _)

@[reassoc]
private lemma Exhaustion.inc_comp_j (E : Exhaustion Y Z f) {m n : ℕ} (h : m ≤ n) :
    E.inc h ≫ E.j n = E.j m :=
  Sigma.hom_ext _ _ fun i ↦ by simp [Exhaustion.inc, Exhaustion.j]

private lemma Exhaustion.inc_comp_inc (E : Exhaustion Y Z f) {l m n : ℕ} (h1 : l ≤ m)
    (h2 : m ≤ n) : E.inc h1 ≫ E.inc h2 = E.inc (h1.trans h2) :=
  Sigma.hom_ext _ _ fun i ↦ by simp [Exhaustion.inc]

private structure Stage (E : Exhaustion Y Z f) (F : ModCat.{v} C)
    (p : (∐ fun i : ι ↦ (yoneda C).obj (Z i)) ⟶ F) (n : ℕ) where
  obj : ModCat.{v} C
  isFiniteFree : isFiniteFree C obj
  toTarget : obj ⟶ F
  fromGen : E.G n ⟶ obj
  fromGen_comp : fromGen ≫ toTarget = E.j n ≫ p

private lemma exists_nextStage {F : ModCat.{v} C} [F.Flat] (E : Exhaustion Y Z f)
    {p : (∐ fun i ↦ (yoneda C).obj (Z i)) ⟶ F} (hp : f ≫ p = 0) (n : ℕ)
    (st : Stage E F p n) :
    ∃ (st' : Stage E F p (n + 1)) (u : st.obj ⟶ st'.obj),
      u ≫ st'.toTarget = st.toTarget ∧
      E.inc n.le_succ ≫ st'.fromGen = st.fromGen ≫ u ∧
      E.fn n ≫ st.fromGen ≫ u = 0 := by
  let hU : isFiniteFree C (E.R n ⊞ E.G n) :=
    isFiniteFree_biprod (isFiniteFree_coproduct_yoneda _) (isFiniteFree_coproduct_yoneda _)
  let hV : isFiniteFree C (st.obj ⊞ E.G (n + 1)) :=
    isFiniteFree_biprod st.isFiniteFree (isFiniteFree_coproduct_yoneda _)
  let d : E.R n ⊞ E.G n ⟶ st.obj ⊞ E.G (n + 1) :=
    biprod.desc (E.fn n ≫ st.fromGen ≫ biprod.inl)
      (st.fromGen ≫ biprod.inl - E.inc n.le_succ ≫ biprod.inr)
  let q : st.obj ⊞ E.G (n + 1) ⟶ F := biprod.desc st.toTarget (E.j (n + 1) ≫ p)
  have hdq : d ≫ q = 0 := by
    apply biprod.hom_ext'
    · simp [d, q, st.fromGen_comp, Exhaustion.j, reassoc_of% E.fn_comp n, hp]
    · simp [d, q, Preadditive.sub_comp, st.fromGen_comp, E.inc_comp_j_assoc]
  obtain ⟨W, hW, a, b, hab, hda⟩ := Flat.exists_factorization_of_comp_eq_zero hU hV d q hdq
  refine ⟨⟨W, hW, b, biprod.inr ≫ a, by simpa [q] using biprod.inr ≫= hab⟩, biprod.inl ≫ a,
    by simpa [q] using biprod.inl ≫= hab, ?_, ?_⟩
  · have h2 := biprod.inr ≫= hda
    simp only [d, biprod.inr_desc_assoc, Preadditive.sub_comp, Category.assoc, comp_zero,
      sub_eq_zero] at h2
    exact h2.symm
  · simpa [d] using biprod.inl ≫= hda

private structure Chain (E : Exhaustion Y Z f) (F : ModCat.{v} C)
    (p : (∐ fun i : ι ↦ (yoneda C).obj (Z i)) ⟶ F) where
  st : ∀ n, Stage E F p n
  u : ∀ n, (st n).obj ⟶ (st (n + 1)).obj
  u_toTarget : ∀ n, u n ≫ (st (n + 1)).toTarget = (st n).toTarget
  inc_fromGen : ∀ n, E.inc n.le_succ ≫ (st (n + 1)).fromGen = (st n).fromGen ≫ u n
  fn_fromGen : ∀ n, E.fn n ≫ (st n).fromGen ≫ u n = 0

private noncomputable def buildStage {F : ModCat.{v} C} [F.Flat] (E : Exhaustion Y Z f)
    {p : (∐ fun i ↦ (yoneda C).obj (Z i)) ⟶ F} (hp : f ≫ p = 0) : ∀ n, Stage E F p n
  | 0 => ⟨E.G 0, isFiniteFree_coproduct_yoneda _, E.j 0 ≫ p, 𝟙 _, Category.id_comp _⟩
  | n + 1 => (exists_nextStage E hp n (buildStage E hp n)).choose

private noncomputable def buildChain {F : ModCat.{v} C} [F.Flat] (E : Exhaustion Y Z f)
    {p : (∐ fun i ↦ (yoneda C).obj (Z i)) ⟶ F} (hp : f ≫ p = 0) : Chain E F p where
  st := buildStage E hp
  u n := (exists_nextStage E hp n (buildStage E hp n)).choose_spec.choose
  u_toTarget n := (exists_nextStage E hp n (buildStage E hp n)).choose_spec.choose_spec.1
  inc_fromGen n := (exists_nextStage E hp n (buildStage E hp n)).choose_spec.choose_spec.2.1
  fn_fromGen n := (exists_nextStage E hp n (buildStage E hp n)).choose_spec.choose_spec.2.2

private lemma Chain.map_toTarget {F : ModCat.{v} C} {E : Exhaustion Y Z f}
    {p : (∐ fun i ↦ (yoneda C).obj (Z i)) ⟶ F} (ch : Chain E F p) {m n : ℕ} (h : m ≤ n) :
    (Functor.ofSequence ch.u).map (homOfLE h) ≫ (ch.st n).toTarget = (ch.st m).toTarget := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [← homOfLE_comp hmk k.le_succ, Functor.map_comp, Category.assoc]
    simpa [Functor.ofSequence_map_homOfLE_succ, ch.u_toTarget k] using ih

private lemma Chain.inc_fromGen_le {F : ModCat.{v} C} {E : Exhaustion Y Z f}
    {p : (∐ fun i ↦ (yoneda C).obj (Z i)) ⟶ F} (ch : Chain E F p) {m n : ℕ} (h : m ≤ n) :
    E.inc h ≫ (ch.st n).fromGen =
      (ch.st m).fromGen ≫ (Functor.ofSequence ch.u).map (homOfLE h) := by
  induction n, h using Nat.le_induction with
  | base =>
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    simp [Exhaustion.inc]
  | succ k hmk ih =>
    rw [← E.inc_comp_inc hmk k.le_succ, Category.assoc, ch.inc_fromGen k, reassoc_of% ih,
      ← Functor.ofSequence_map_homOfLE_succ ch.u k, ← Functor.map_comp]
    rfl

private noncomputable def Chain.genToColimit {F : ModCat.{v} C} {E : Exhaustion Y Z f}
    {p : (∐ fun i ↦ (yoneda C).obj (Z i)) ⟶ F} (ch : Chain E F p) :
    (∐ fun i : ι ↦ (yoneda C).obj (Z i)) ⟶ colimit (Functor.ofSequence ch.u) :=
  Sigma.desc fun i ↦
    let n := (E.covS i).choose
    Sigma.ι (fun a : E.S n ↦ (yoneda C).obj (Z a.val)) ⟨i, (E.covS i).choose_spec⟩ ≫
      (ch.st n).fromGen ≫ colimit.ι (Functor.ofSequence ch.u) n

private lemma Chain.j_comp_genToColimit {F : ModCat.{v} C} {E : Exhaustion Y Z f}
    {p : (∐ fun i ↦ (yoneda C).obj (Z i)) ⟶ F} (ch : Chain E F p) (n : ℕ) :
    E.j n ≫ ch.genToColimit = (ch.st n).fromGen ≫ colimit.ι (Functor.ofSequence ch.u) n := by
  refine Sigma.hom_ext _ _ fun ⟨i, hi⟩ ↦ ?_
  let m := (E.covS i).choose
  have hm : i ∈ E.S m := (E.covS i).choose_spec
  have hcomp {a b : ℕ} (hab : a ≤ b) (ha : i ∈ E.S a) :
      Sigma.ι (fun x : E.S a ↦ (yoneda C).obj (Z x.val)) ⟨i, ha⟩ ≫
        (ch.st a).fromGen ≫ colimit.ι (Functor.ofSequence ch.u) a =
      Sigma.ι (fun x : E.S b ↦ (yoneda C).obj (Z x.val)) ⟨i, E.monoS hab ha⟩ ≫
        (ch.st b).fromGen ≫ colimit.ι (Functor.ofSequence ch.u) b := by
    rw [← colimit.w (Functor.ofSequence ch.u) (homOfLE hab), ← reassoc_of% (ch.inc_fromGen_le hab)]
    simp [Exhaustion.inc]
  simp only [Exhaustion.j, Sigma.ι_comp_map'_assoc, Category.id_comp, Chain.genToColimit,
    Sigma.ι_comp_desc]
  exact (hcomp (le_max_right n m) hm).trans (hcomp (le_max_left n m) hi).symm

/-- Every countably presented flat module is a retract of a sequential colimit of finite free
modules (with no smallness hypothesis on `C`). -/
theorem Flat.exists_retract_colimit_isFiniteFree {F : ModCat.{v} C} [F.Flat]
    (e : cokernel f ≅ F) :
    ∃ (D : ℕ ⥤ ModCat.{v} C),
      (∀ n, isFiniteFree C (D.obj n)) ∧ Nonempty (Retract F (colimit D)) := by
  let E := mkExhaustion (Y := Y) (Z := Z) (f := f)
  let p : (∐ fun i ↦ (yoneda C).obj (Z i)) ⟶ F := cokernel.π f ≫ e.hom
  have hp : f ≫ p = 0 := by simp [p]
  let ch := buildChain E hp
  let D : ℕ ⥤ ModCat.{v} C := Functor.ofSequence ch.u
  let q : colimit D ⟶ F := colimit.desc D
    { pt := F
      ι :=
        { app n := (ch.st n).toTarget
          naturality m n g := by
            rw [Subsingleton.elim g (homOfLE (leOfHom g))]
            simpa [D] using ch.map_toTarget (leOfHom g) } }
  have hfσ : f ≫ ch.genToColimit = 0 := by
    refine Sigma.hom_ext _ _ fun j ↦ ?_
    obtain ⟨n, hn⟩ := E.covT j
    have hstep : Sigma.ι (fun k : κ ↦ (yoneda C).obj (Y k)) j ≫ f ≫ ch.genToColimit =
        Sigma.ι (fun k : E.T n ↦ (yoneda C).obj (Y k.val)) ⟨j, hn⟩ ≫
          E.fn n ≫ E.j n ≫ ch.genToColimit := by
      simp [Exhaustion.j, reassoc_of% E.fn_comp n]
    rw [hstep, ch.j_comp_genToColimit n, ← colimit.w D (homOfLE n.le_succ)]
    simp [D, Functor.ofSequence_map_homOfLE_succ, reassoc_of% ch.fn_fromGen n]
  let s : F ⟶ colimit D := e.inv ≫ cokernel.desc f ch.genToColimit hfσ
  have hps : cokernel.π f ≫ e.hom ≫ s = ch.genToColimit := by simp [s]
  have hsq : s ≫ q = 𝟙 F := by
    rw [← cancel_epi p, Category.comp_id]
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    obtain ⟨n, hn⟩ := E.covS i
    have hi : Sigma.ι (fun a : ι ↦ (yoneda C).obj (Z a)) i =
        Sigma.ι (fun a : E.S n ↦ (yoneda C).obj (Z a.val)) ⟨i, hn⟩ ≫ E.j n := by
      simp [Exhaustion.j]
    rw [hi, Category.assoc, Category.assoc, reassoc_of% hps,
      reassoc_of% ch.j_comp_genToColimit n, colimit.ι_desc, (ch.st n).fromGen_comp, Category.assoc]
  exact ⟨D, fun n ↦ (ch.st n).isFiniteFree, ⟨Retract.mk s q hsq⟩⟩

/-- Any countably presented flat module has projective dimension at most `1` (with no smallness
hypothesis on `C`). -/
theorem Flat.hasProjectiveDimensionLE_one_of_cokernel {F : ModCat.{v} C} [F.Flat]
    (e : cokernel f ≅ F) : HasProjectiveDimensionLE F 1 := by
  obtain ⟨D, hD, ⟨r⟩⟩ := Flat.exists_retract_colimit_isFiniteFree e
  have (n : ℕ) : Projective (D.obj n) := projective_of_isFiniteFree (hD n)
  have : Projective (∐ D.obj) := Projective.of_isColimit_cofan (coproductIsCoproduct D.obj)
  -- Use the telescope directly rather than `hasProjectiveDimensionLT_succ_of_isColimit` to avoid
  -- requiring `EnoughProjectives`.
  have : HasProjectiveDimensionLE (colimit D) 1 :=
    (shortExact_telescopeShortComplex D (colimit.isColimit D)).hasProjectiveDimensionLT_X₃ 1
      (inferInstanceAs (HasProjectiveDimensionLT (∐ D.obj) 1))
      (inferInstanceAs (HasProjectiveDimensionLT (∐ D.obj) 2))
  exact r.hasProjectiveDimensionLT 2

end CountableFlatRetract

/-- **Jensen's lemma:** over an essentially small preadditive category, every `ℵ₁`-presentable
flat module has projective dimension at most `1`. -/
theorem Flat.hasProjectiveDimensionLE_one [EssentiallySmall.{v} C] (F : ModCat.{v} C) [F.Flat]
    [IsCardinalPresentable F (Cardinal.aleph.{v} 1)] :
    HasProjectiveDimensionLE F 1 := by
  obtain ⟨ι, κ, hι, hκ, Y, Z, f, ⟨e⟩⟩ := (isCardinalPresentable_aleph_one_iff F).1 inferInstance
  exact Flat.hasProjectiveDimensionLE_one_of_cokernel e

end TauCeti.ModCat
