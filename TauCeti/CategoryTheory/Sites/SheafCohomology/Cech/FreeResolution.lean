/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Ext.FilteredColimit
public import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda
public import Mathlib.CategoryTheory.Sites.Hypercover.Zero
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Tactic.Abel

/-!
# The free resolution of a covering family

Let `E` be a family of morphisms `E.X i ⟶ U` in a category `C`. For a topology on `C`, this file
constructs the complex of abelian sheaves
`⋯ ⟶ ⨁ ℤ[E.X i ×_U E.X j] ⟶ ⨁ ℤ[E.X i] ⟶ ℤ[U] ⟶ 0`, where `ℤ[V]` is the free abelian sheaf on
`V`, and shows that it is a resolution of `ℤ[U]` when `E` is a covering.

No fibre products need to exist for the construction. The term of degree `n` is the free abelian
sheaf on the presheaf of sets `cechPresheaf E n`, whose sections over `W` are the morphisms `W ⟶ U`
together with `n` lifts to members of `E`. It is exact in positive degrees already as a complex of
presheaves, by the contracting homotopy which prepends a chosen lift. When the fibre products of
`n` members of `E` over `U` exist, `cechPresheaf E n` is the coproduct of the presheaves which they
represent, so for finite `E` the term of degree `n` is a finite biproduct of free abelian sheaves
on objects of `C`.

The files on Čech complexes in `TauCeti/CategoryTheory/Sites/SheafCohomology/Cech` take a family in
a category with finite products. The construction here asks only for the fibre products of members
of `E`, and only where they are used.

## Main definitions

* `TauCeti.CategoryTheory.cechPresheaf`: the presheaf of morphisms to `U` with `n` lifts.
* `TauCeti.CategoryTheory.cechFreeD`: the differential of the complex of free abelian presheaves.
* `TauCeti.CategoryTheory.cechFreeSheaf`, `TauCeti.CategoryTheory.cechFreeSheafπ`: the terms of the
  complex of sheaves and its augmentation to the free abelian sheaf on `U`.

## Main results

* `TauCeti.CategoryTheory.exact_cechFreeD`: the complex of presheaves is exact in positive degrees.
* `TauCeti.CategoryTheory.isColimitCechCofan`: `cechPresheaf E n` as a coproduct of representable
  presheaves.
* `TauCeti.CategoryTheory.isBilimitCechFreeSheafBicone`: the terms as finite biproducts.
* `TauCeti.CategoryTheory.exists_shortExact_cechFreeSheafπ`: the resolution of a covering family.

## References

* [Stacks: Tag 03AU](https://stacks.math.columbia.edu/tag/03AU), Lemma 21.9.6, for the free complex
  of a family.
-/

public section

noncomputable section

universe v u

open CategoryTheory Limits Opposite

namespace TauCeti.CategoryTheory

/-! ### The free complex of a map of sets -/

section Types

universe w w'

variable {B : Type w} {E : B → Type w'}

/-- The `j`-th face map, forgetting the `j`-th entry of a tuple in a fibre. -/
@[expose]
def fibreFace (n : ℕ) (j : Fin (n + 1)) (x : Σ b, Fin (n + 1) → E b) : Σ b, Fin n → E b :=
  ⟨x.1, fun k ↦ x.2 (j.succAbove k)⟩

/-- The alternating sum of the face maps. -/
@[expose]
def fibreD (n : ℕ) :
    FreeAddCommGroup (Σ b, Fin (n + 1) → E b) →+ FreeAddCommGroup (Σ b, Fin n → E b) :=
  FreeAddCommGroup.lift fun x ↦
    ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • FreeAddCommGroup.of (fibreFace n j x)

lemma fibreD_of (n : ℕ) (x : Σ b, Fin (n + 1) → E b) :
    fibreD n (.of x) =
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • FreeAddCommGroup.of (fibreFace n j x) :=
  FreeAddCommGroup.lift_apply_of _ _

/-- The differentials are natural for maps of sets over a map of bases. -/
lemma map_fibreD {B' : Type*} {E' : B' → Type*} (φ : B → B') (ψ : ∀ b, E b → E' (φ b)) (n : ℕ)
    (z : FreeAddCommGroup (Σ b, Fin (n + 1) → E b)) :
    FreeAddCommGroup.map (fun x ↦ ⟨φ x.1, fun k ↦ ψ x.1 (x.2 k)⟩) (fibreD n z) =
      fibreD n (FreeAddCommGroup.map (fun x ↦ ⟨φ x.1, fun k ↦ ψ x.1 (x.2 k)⟩) z) := by
  induction z using FreeAddCommGroup.induction_on with
  | zero => simp
  | of x =>
    rw [fibreD_of, map_sum]
    refine Eq.trans ?_ (fibreD_of n _).symm
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul]
    rfl
  | neg x h => rw [map_neg, map_neg, h, map_neg, map_neg]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The map prepending an entry `e b` to the tuples in the fibre over `b`, when there is one. -/
def fibreH (e : ∀ b, Option (E b)) (n : ℕ) :
    FreeAddCommGroup (Σ b, Fin n → E b) →+ FreeAddCommGroup (Σ b, Fin (n + 1) → E b) :=
  FreeAddCommGroup.lift fun x ↦
    (e x.1).elim 0 fun y ↦ .of ⟨x.1, Fin.cons y x.2⟩

lemma fibreH_of (e : ∀ b, Option (E b)) (n : ℕ) {b : B} {y : E b} (hy : e b = some y)
    (x : Fin n → E b) :
    fibreH e n (.of ⟨b, x⟩) = .of ⟨b, Fin.cons y x⟩ := by
  simp [fibreH, hy]

lemma fibreD_cons (n : ℕ) {b : B} (y : E b) (x : Fin (n + 1) → E b) :
    fibreD (n + 1) (.of ⟨b, Fin.cons y x⟩) = .of ⟨b, x⟩ -
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) •
        FreeAddCommGroup.of
          (⟨b, Fin.cons y fun k ↦ x (j.succAbove k)⟩ : Σ b, Fin (n + 1) → E b) := by
  rw [fibreD_of, Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : (fun k ↦ (Fin.cons y x : Fin (n + 2) → E b) (j.succ.succAbove k)) =
      Fin.cons y fun k ↦ x (j.succAbove k) := by
    ext k
    cases k using Fin.cases <;> simp
  rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  exact congrArg (fun t ↦ -((-1 : ℤ) ^ (j : ℕ) • FreeAddCommGroup.of (⟨b, t⟩ : Σ b, _ → E b))) h

/-- Prepending an entry is a contracting homotopy on the fibres where it is defined. -/
lemma fibreD_fibreH_of (e : ∀ b, Option (E b)) (n : ℕ) {b : B} {y : E b} (hy : e b = some y)
    (x : Fin (n + 1) → E b) :
    fibreD (n + 1) (fibreH e (n + 1) (.of ⟨b, x⟩)) =
      .of ⟨b, x⟩ - fibreH e n (fibreD n (.of ⟨b, x⟩)) := by
  rw [fibreH_of e _ hy, fibreD_cons, fibreD_of, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_zsmul, fibreFace, fibreH_of e n hy]

lemma fibreD_fibreD (n : ℕ) (z : FreeAddCommGroup (Σ b, Fin (n + 2) → E b)) :
    fibreD n (fibreD (n + 1) z) = 0 := by
  classical
  induction n with
  | zero => 
    induction z using FreeAddCommGroup.induction_on with
    | zero => simp
    | of x =>
      have h (f : Fin 0 → E x.1) : f = Fin.elim0 := Subsingleton.elim _ _
      simp only [fibreD_of, map_sum, map_zsmul, fibreFace, h]
      simp [Fin.sum_univ_succ]
    | neg x h => rw [map_neg, map_neg, h, neg_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | succ n ih =>
    induction z using FreeAddCommGroup.induction_on with
    | zero => simp
    | of x =>
      obtain ⟨b, x⟩ := x
      -- Use the homotopy prepending the first entry of `x` in the fibre over `b`.
      let e : ∀ b', Option (E b') := fun b' ↦ if h : b = b' then some (h ▸ x 0) else none
      have he : e b = some (x 0) := by simp [e]
      -- The identity `d h = 1 - h d` extends to sums of generators over `b`.
      have key := fibreD_fibreH_of e (n + 1) he (Fin.tail x)
      rw [fibreH_of e _ he, Fin.cons_self_tail] at key
      rw [key, map_sub, sub_eq_zero]
      have h (w : FreeAddCommGroup (Σ b, Fin (n + 1) → E b)) (hw : w ∈ AddSubgroup.closure
          (Set.range fun t : Fin (n + 1) → E b ↦ FreeAddCommGroup.of (⟨b, t⟩ : Σ b, _ → E b))) :
          fibreD (n + 1) (fibreH e (n + 1) w) = w - fibreH e n (fibreD n w) := by
        induction hw using AddSubgroup.closure_induction with
        | mem w hw => obtain ⟨t, rfl⟩ := hw; exact fibreD_fibreH_of e n he t
        | zero => simp
        | add w w' _ _ hw hw' => simp only [map_add, hw, hw']; abel
        | neg w _ hw => simp only [map_neg, hw]; abel
      rw [h, ih, map_zero, sub_zero]
      rw [fibreD_of]
      exact sum_mem fun j _ ↦ zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self _)) _
    | neg x h => rw [map_neg, map_neg, h, neg_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- The free complex of a map of sets is exact in positive degrees: a cycle is a boundary. -/
lemma exists_fibreD_eq (n : ℕ) (z : FreeAddCommGroup (Σ b, Fin (n + 1) → E b))
    (hz : fibreD n z = 0) : ∃ y, fibreD (n + 1) y = z := by
  classical
  let e : ∀ b, Option (E b) := fun b ↦ if h : Nonempty (E b) then some h.some else none
  refine ⟨fibreH e (n + 1) z, ?_⟩
  suffices h : fibreD (n + 1) (fibreH e (n + 1) z) = z - fibreH e n (fibreD n z) by
    rw [h, hz, map_zero, sub_zero]
  clear hz
  induction z using FreeAddCommGroup.induction_on with
  | zero => simp
  | of x =>
    obtain ⟨b, x⟩ := x
    have hb : Nonempty (E b) := ⟨x 0⟩
    exact fibreD_fibreH_of e n (y := hb.some) (by simp [e, hb]) x
  | neg x h => simp only [map_neg, h]; abel
  | add x y hx hy => simp only [map_add, hx, hy]; abel

end Types

/-! ### The free complex of a family of morphisms -/

section Presheaf

variable {C : Type u} [Category.{v} C] {U : C} (E : PreZeroHypercover.{v} U)

/-- The lifts of a morphism `g : W ⟶ U` to the members of the family `E`. -/
abbrev CechLift {W : C} (g : W ⟶ U) : Type v :=
  Σ i : E.I₀, { s : W ⟶ E.X i // s ≫ E.f i = g }

variable {E} in
/-- Restriction of a lift along a morphism. -/
@[expose]
def CechLift.restrict {W W' : C} (r : W' ⟶ W) {g : W ⟶ U} (x : CechLift E g) :
    CechLift E (r ≫ g) :=
  ⟨x.1, r ≫ x.2.1, by rw [Category.assoc, x.2.2]⟩

variable {E} in
lemma CechLift.ext {W : C} {g : W ⟶ U} {x y : CechLift E g} (h₁ : x.1 = y.1)
    (h₂ : x.2.1 ≫ eqToHom (congrArg E.X h₁) = y.2.1) : x = y := by
  obtain ⟨i, x, hx⟩ := x
  obtain ⟨j, y, hy⟩ := y
  obtain rfl : i = j := h₁
  obtain rfl : x = y := by simpa using h₂
  rfl

variable {E} in
lemma CechLift.ext' {W : C} {n : ℕ} {x y : Σ g : W ⟶ U, Fin n → CechLift E g} (h : x.1 = y.1)
    (h₁ : ∀ k, (x.2 k).1 = (y.2 k).1)
    (h₂ : ∀ k, (x.2 k).2.1 ≫ eqToHom (congrArg E.X (h₁ k)) = (y.2 k).2.1) : x = y := by
  obtain ⟨g, x⟩ := x
  obtain ⟨g', y⟩ := y
  obtain rfl : g = g' := h
  exact congrArg _ (funext fun k ↦ CechLift.ext (h₁ k) (h₂ k))

variable {E} in
/-- Restriction of a morphism to `U` with `n` lifts along a morphism. -/
@[expose]
def cechRestrict {W W' : C} (r : W' ⟶ W) {n : ℕ} (x : Σ g : W ⟶ U, Fin n → CechLift E g) :
    Σ g : W' ⟶ U, Fin n → CechLift E g :=
  ⟨r ≫ x.1, fun k ↦ (x.2 k).restrict r⟩

/-- The presheaf whose sections over `W` are the morphisms `W ⟶ U` with `n` lifts to members of
the family `E`. For `n = 0` this is the presheaf represented by `U`, and for `n + 1` it is the
coproduct of the presheaves represented by the fibre products of `n + 1` members. -/
@[expose, simps]
def cechPresheaf (n : ℕ) : Cᵒᵖ ⥤ Type v where
  obj W := Σ g : W.unop ⟶ U, Fin n → CechLift E g
  map r := TypeCat.ofHom (cechRestrict r.unop)
  map_id W := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact CechLift.ext' (Category.id_comp _) (fun _ ↦ rfl) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _)
  map_comp r s := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact CechLift.ext' (Category.assoc _ _ _) (fun _ ↦ rfl) fun _ ↦
      (Category.comp_id _).trans (Category.assoc _ _ _)

/-- The free abelian presheaf on `cechPresheaf E n`. -/
abbrev cechFree (n : ℕ) : Cᵒᵖ ⥤ AddCommGrpCat.{v} := cechPresheaf E n ⋙ AddCommGrpCat.free

/-- The differential of the free complex of the family `E`. -/
@[expose]
def cechFreeD (n : ℕ) : cechFree E (n + 1) ⟶ cechFree E n where
  app W := AddCommGrpCat.ofHom (fibreD n)
  naturality W W' r := by
    ext z
    exact (map_fibreD (fun g ↦ r.unop ≫ g) (fun _ x ↦ x.restrict r.unop) n z).symm

lemma cechFreeD_app_apply (n : ℕ) (W : Cᵒᵖ) (z : (cechFree E (n + 1)).obj W) :
    (cechFreeD E n).app W z = fibreD n z :=
  rfl

@[reassoc]
lemma cechFreeD_comp_cechFreeD (n : ℕ) : cechFreeD E (n + 1) ≫ cechFreeD E n = 0 := by
  ext W z
  exact fibreD_fibreD n _

/-- The free complex of the family `E` is exact in positive degrees, as a complex of presheaves. -/
lemma exact_cechFreeD (n : ℕ) :
    (ShortComplex.mk _ _ (cechFreeD_comp_cechFreeD E n)).Exact := by
  rw [ShortComplex.exact_iff_forall_function_exact]
  refine fun W z ↦ ⟨exists_fibreD_eq n z, ?_⟩
  rintro ⟨y, rfl⟩
  exact fibreD_fibreD n y

/-- The syzygies of the free complex: short exact sequences of presheaves. -/
lemma shortExact_cechFree_kernel (n : ℕ) :
    (ShortComplex.mk (kernel.ι (cechFreeD E (n + 1)))
      (kernel.lift (cechFreeD E n) _ (cechFreeD_comp_cechFreeD E n))
      (by rw [← cancel_mono (kernel.ι _), Category.assoc, kernel.lift_ι, kernel.condition,
        zero_comp])).ShortExact where
  exact := by
    refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun k hk ↦
      ⟨kernel.lift _ k ?_, kernel.lift_ι _ _ _⟩)
    rw [← kernel.lift_ι (cechFreeD E n) _ (cechFreeD_comp_cechFreeD E n), reassoc_of% hk, zero_comp]
  mono_f := inferInstance
  epi_g := (ShortComplex.exact_iff_epi_kernel_lift _).1 (exact_cechFreeD E n)

/-- The degree zero term of the free complex is the free abelian presheaf on `U`. -/
@[expose]
def cechPresheafZeroIso : cechPresheaf E 0 ≅ yoneda.obj U :=
  NatIso.ofComponents (fun W ↦ (Equiv.toIso
    { toFun := fun x ↦ x.1
      invFun := fun g ↦ ⟨g, Fin.elim0⟩
      left_inv := fun x ↦ CechLift.ext' rfl (fun k ↦ k.elim0) (fun k ↦ k.elim0)
      right_inv := fun _ ↦ rfl })) (by intros; rfl)

variable {E} in
/-- The wide pullback of `E.X (a 0), …, E.X (a n)` over `U`. -/
abbrev cechProd {n : ℕ} (a : Fin n → E.I₀)
    [HasWidePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)] : C :=
  widePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)

section

variable {n : ℕ} [∀ a : Fin n → E.I₀, HasWidePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)]

/-- The cofan exhibiting `cechPresheaf E n` as the coproduct of the presheaves represented by the
fibre products of `n` members of the family. -/
@[expose]
def cechCofan : Cofan fun a : Fin n → E.I₀ ↦ yoneda.obj (cechProd a) :=
  Cofan.mk (cechPresheaf E n) fun a ↦
    { app := fun W ↦ TypeCat.ofHom fun t ↦ ⟨t ≫ WidePullback.base _, fun k ↦
        ⟨a k, t ≫ WidePullback.π _ k, by rw [Category.assoc, WidePullback.π_arrow]⟩⟩
      naturality := fun W W' r ↦ by
        refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
        exact CechLift.ext' (Category.assoc _ _ _) (fun _ ↦ rfl) fun _ ↦
          (Category.comp_id _).trans (Category.assoc _ _ _) }

/-- The morphism to a fibre product of `n` members given by a section of `cechPresheaf E n`. -/
abbrev cechToProd {W : C} (x : Σ g : W ⟶ U, Fin n → CechLift E g) :
    W ⟶ cechProd fun k ↦ (x.2 k).1 :=
  WidePullback.lift x.1 (fun k ↦ (x.2 k).2.1) fun k ↦ (x.2 k).2.2

variable {E} in
lemma cechToProd_π {W : C} (x : Σ g : W ⟶ U, Fin n → CechLift E g) (j : Fin n) :
    cechToProd E x ≫ WidePullback.π (fun k ↦ E.f (x.2 k).1) j = (x.2 j).2.1 :=
  WidePullback.lift_π _ _ _ _ _

variable {E} in
lemma cechToProd_base {W : C} (x : Σ g : W ⟶ U, Fin n → CechLift E g) :
    cechToProd E x ≫ WidePullback.base (fun k ↦ E.f (x.2 k).1) = x.1 :=
  WidePullback.lift_base _ _ _ _

variable {E} in
lemma comp_cechToProd {W W' : C} (r : W' ⟶ W) (x : Σ g : W ⟶ U, Fin n → CechLift E g) :
    r ≫ cechToProd E x = cechToProd E (cechRestrict r x) := by
  refine WidePullback.hom_ext _ _ _ (fun j ↦ ?_) ?_
  · rw [Category.assoc, cechToProd_π]
    exact (cechToProd_π (cechRestrict r x) j).symm
  · rw [Category.assoc, cechToProd_base]
    exact (cechToProd_base (cechRestrict r x)).symm

/-- `cechPresheaf E n` is the coproduct of the presheaves represented by the fibre products of `n`
members of the family. -/
def isColimitCechCofan : IsColimit (cechCofan E (n := n)) :=
  Cofan.IsColimit.mk _
    (fun t ↦
      { app := fun W ↦ TypeCat.ofHom fun x ↦ (t.inj fun k ↦ (x.2 k).1).app W (cechToProd E x)
        naturality := fun W W' r ↦ by
          refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
          refine Eq.trans ?_ (ConcreteCategory.congr_hom ((t.inj fun k ↦ (x.2 k).1).naturality r) _)
          exact congrArg ((t.inj fun k ↦ (x.2 k).1).app W') (comp_cechToProd r.unop x).symm })
    (fun t a ↦ by
      ext W : 2
      refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
      exact congrArg ((t.inj a).app W) (WidePullback.hom_ext _ _ _
        (fun j ↦ WidePullback.lift_π _ _ _ _ _) (WidePullback.lift_base _ _ _ _)))
    (fun t m hm ↦ by
      ext W : 2
      refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
        (hm fun k ↦ (x.2 k).1) W) (cechToProd E x))
      refine congrArg (m.app W) (CechLift.ext' (cechToProd_base x).symm (fun _ ↦ rfl) fun k ↦ ?_)
      exact (Category.comp_id _).trans (cechToProd_π x k).symm)

end

end Presheaf

/-! ### The free resolution of sheaves -/

section Sheaf

variable {C : Type u} [Category.{v} C] {U : C} (E : PreZeroHypercover.{v} U)
  (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v}]

/-- The terms of the free complex of sheaves of the family `E`. -/
abbrev cechFreeSheaf (n : ℕ) : Sheaf J AddCommGrpCat.{v} :=
  (presheafToSheaf J AddCommGrpCat.{v}).obj (cechFree E n)

/-- The augmentation of the free complex of sheaves of the family `E`, onto the free abelian sheaf
on `U`. -/
@[expose]
def cechFreeSheafπ : cechFreeSheaf E J 1 ⟶ (freeYonedaSheafFunctor J).obj U :=
  (presheafToSheaf J AddCommGrpCat.{v}).map
    (cechFreeD E 0 ≫ Functor.whiskerRight (cechPresheafZeroIso E).hom AddCommGrpCat.free)

section

variable {n : ℕ} [∀ a : Fin n → E.I₀, HasWidePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)]

/-- The terms of the free complex of sheaves, as a colimit cofan on the free abelian sheaves on the
fibre products of `n` members of the family. -/
@[expose]
def isColimitCechFreeSheafCofan :
    IsColimit (Cofan.mk (cechFreeSheaf E J n) fun a : Fin n → E.I₀ ↦
      ((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free.{v} ⋙
        presheafToSheaf J AddCommGrpCat.{v}).map (Y := cechPresheaf E n) ((cechCofan E).inj a)) :=
  isColimitMapCoconeCofanMkEquiv ((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free.{v} ⋙
    presheafToSheaf J AddCommGrpCat.{v}) _ _ (isColimitOfPreserves
    ((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free.{v} ⋙
      presheafToSheaf J AddCommGrpCat.{v}) (isColimitCechCofan E))

/-- The terms of the free complex of sheaves of `E`, as a bicone on the free abelian sheaves on the
fibre products of `n` members of the family. -/
@[expose]
def cechFreeSheafBicone :
    Bicone fun a : Fin n → E.I₀ ↦ (freeYonedaSheafFunctor J).obj (cechProd a) :=
  Bicone.ofColimitCocone (isColimitCechFreeSheafCofan E J)

/-- For a finite family, the terms of the free complex of sheaves are the biproducts of the free
abelian sheaves on the fibre products of members of the family. -/
def isBilimitCechFreeSheafBicone [Finite E.I₀] : (cechFreeSheafBicone E J (n := n)).IsBilimit :=
  haveI := Fintype.ofFinite (Fin n → E.I₀)
  biconeIsBilimitOfColimitCoconeOfIsColimit _

end

/-- On the summand of a member of the family, the augmentation is the map induced by the structure
morphism to `U`. -/
lemma cechFreeSheafBicone_ι_comp_cechFreeSheafπ
    [∀ a : Fin 1 → E.I₀, HasWidePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)]
    (a : Fin 1 → E.I₀) :
    (cechFreeSheafBicone E J).ι a ≫ cechFreeSheafπ E J =
      (freeYonedaSheafFunctor J).map (WidePullback.base _) := by
  refine ((presheafToSheaf J AddCommGrpCat.{v}).map_comp _ _).symm.trans
    (congrArg (presheafToSheaf J AddCommGrpCat.{v}).map ?_)
  ext W : 2
  refine AddCommGrpCat.hom_ext (FreeAddCommGroup.lift_ext _ _ fun s ↦ ?_)
  refine (congrArg (FreeAddCommGroup.map ((cechPresheafZeroIso E).hom.app W))
    (fibreD_of 0 (((cechCofan E).inj a).app W s))).trans ?_
  rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  rfl

/-- The augmentation of the free complex of sheaves of a covering family is an epimorphism. -/
lemma epi_cechFreeSheafπ
    [∀ a : Fin 1 → E.I₀, HasWidePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)]
    (hE : E.sieve₀ ∈ J U) : Epi (cechFreeSheafπ E J) := by
  refine Preadditive.epi_of_cancel_zero _ fun {F} h hh ↦ ?_
  -- The morphism `h` is a section `s` of `F` over `U`, and it vanishes on the members of `E`.
  apply (freeYonedaSheafSectionsEquiv J U F).injective
  rw [map_zero]
  have hF : Presieve.IsSheaf J (F.obj ⋙ forget AddCommGrpCat.{v}) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      ((sheafCompose J (forget AddCommGrpCat.{v})).obj F).property
  refine (hF _ hE).isSeparatedFor.ext fun W f hf ↦ ?_
  obtain ⟨_, r, _, ⟨i⟩, rfl⟩ := hf
  let l : E.X i ⟶ cechProd fun _ : Fin 1 ↦ i :=
    WidePullback.lift (E.f i) (fun _ ↦ 𝟙 _) fun _ ↦ Category.id_comp _
  have hl : l ≫ WidePullback.base _ = E.f i := WidePullback.lift_base _ _ _ _
  have h₀ : F.obj.map (WidePullback.base fun _ : Fin 1 ↦ E.f i).op
      (freeYonedaSheafSectionsEquiv J U F h) = 0 := by
    have h₁ : (freeYonedaSheafFunctor J).map (WidePullback.base fun _ : Fin 1 ↦ E.f i) ≫ h = 0 :=
      (congrArg (· ≫ h) (cechFreeSheafBicone_ι_comp_cechFreeSheafπ E J fun _ ↦ i).symm).trans <|
        (Category.assoc _ _ _).trans <|
          (congrArg ((cechFreeSheafBicone E J).ι (fun _ ↦ i) ≫ ·) hh).trans comp_zero
    rw [← freeYonedaSheafSectionsEquiv_naturality_left, h₁, map_zero]
  have h₁ : F.obj.map (r ≫ E.f i).op (freeYonedaSheafSectionsEquiv J U F h) = 0 := by
    rw [← hl, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, h₀, map_zero, map_zero]
  exact h₁.trans (map_zero (F.obj.map (r ≫ E.f i).op).hom).symm

/-- **The free resolution of a covering family.** For a covering family `E` of `U`, the free
abelian sheaf on `U` is the quotient of the degree one term of the free complex of `E` by a sheaf
which is resolved by the terms of higher degree. -/
theorem exists_shortExact_cechFreeSheafπ
    [∀ a : Fin 1 → E.I₀, HasWidePullback U (fun k ↦ E.X (a k)) fun k ↦ E.f (a k)]
    (hE : E.sieve₀ ∈ J U) {P : ObjectProperty (Sheaf J AddCommGrpCat.{v})}
    (hP : ∀ n, P (cechFreeSheaf E J (n + 1))) :
    ∃ (N : Sheaf J AddCommGrpCat.{v}) (f : N ⟶ cechFreeSheaf E J 1)
      (w : f ≫ cechFreeSheafπ E J = 0),
        P.IsResolved N ∧ (ShortComplex.mk f (cechFreeSheafπ E J) w).ShortExact := by
  let a := presheafToSheaf J AddCommGrpCat.{v}
  let d := cechFreeD E 0 ≫ Functor.whiskerRight (cechPresheafZeroIso E).hom AddCommGrpCat.free
  have hd : kernel.ι (cechFreeD E 0) ≫ d = 0 := by
    rw [← Category.assoc, kernel.condition, zero_comp]
  have hS : (ShortComplex.mk _ _ hd).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun k hk ↦
      ⟨kernel.lift _ k (by
        rw [← cancel_mono (Functor.whiskerRight (cechPresheafZeroIso E).hom AddCommGrpCat.free),
          Category.assoc, zero_comp]
        exact hk), kernel.lift_ι _ _ _⟩)
  have := epi_cechFreeSheafπ E J hE
  refine ⟨a.obj (kernel (cechFreeD E 0)), a.map (kernel.ι _), ?_, ?_, ?_⟩
  · exact (a.map_comp _ _).symm.trans ((congrArg a.map hd).trans (a.map_zero _ _))
  · have hK (n : ℕ) := (shortExact_cechFree_kernel E n).map_of_exact a
    exact ⟨fun n ↦ a.obj (kernel (cechFreeD E n)), rfl, fun n ↦
      ⟨cechFreeSheaf E J (n + 2), _, _, (ShortComplex.map _ a).zero, hP (n + 1), hK n⟩⟩
  · exact { exact := hS.map a
            mono_f := inferInstanceAs (Mono (a.map _))
            epi_g := this }

end Sheaf

end TauCeti.CategoryTheory
