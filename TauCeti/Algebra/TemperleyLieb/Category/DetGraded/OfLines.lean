/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.Algebra.TemperleyLieb.Category.DetGraded.Lift
public import TauCeti.Algebra.TemperleyLieb.Category.Rigid
public import TauCeti.Algebra.TemperleyLieb.Category.TensorPow
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Two
import TauCeti.CategoryTheory.Monoidal.EqToHom

/-!
# Functors out of the determinant-graded Temperley–Lieb category from an object and lines

Let `W : A ⥤ D` be a braided `R`-linear functor between braided `R`-linear monoidal categories, and
let `G : TLCat R δ ⥤ D` be a monoidal `R`-linear functor with `G (of 1) ≅ W V` for an object `V` of
`A`.
Suppose that `A` has objects `L a`, `a ∈ ℤ`, with `L a ⊗ L b ≅ L (a + b)` and `𝟙_ A ≅ L 0`, which
`W` sends to the unit, compatibly with these isomorphisms. If the cap and the cup of `G` come from
morphisms `V ⊗ V ⟶ L 1` and `L 1 ⟶ V ⊗ V` of `A`, then the objects `V^⊗n ⊗ L a` and these morphisms
are lifting data in the sense of `TauCeti.TLDetCat.LiftData`. So if `W` is faithful,
`TauCeti.TLDetCat.LiftData.functor` is a monoidal functor `TLDetCat R δ ⥤ A` over `G` with value
`V^⊗n ⊗ L a` at `(n, a)`. The lifting data themselves need neither the linearity nor `W` faithful.

The example in mind is the restriction `W` from the representations of `GL₂` to those of `SL₂`, with
`V` the standard representation of `GL₂` and `L a` the `a`-th power of the determinant.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLDetCat

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe u

variable {A D : Type*} [Category* A] [Category* D] [MonoidalCategory A] [MonoidalCategory D]

/-- A family of objects `L a`, `a ∈ ℤ`, multiplying as `ℤ` does, which a monoidal functor `W` sends
to the unit object, compatibly with the unit and the multiplication. -/
structure Lines (W : A ⥤ D) [W.Monoidal] where
  /-- The line in degree `a`. -/
  obj : ℤ → A
  /-- `W` sends each line to the unit object, up to isomorphism. -/
  iso (a : ℤ) : W.obj (obj a) ≅ 𝟙_ D
  /-- The line in degree `0` is the unit object, up to isomorphism. -/
  one : 𝟙_ A ≅ obj 0
  /-- Lines multiply by addition of degrees. -/
  mul (a b : ℤ) : obj a ⊗ obj b ≅ obj (a + b)
  /-- The isomorphism `one` lies over the identity of the unit object. -/
  ε_comp_map_one : ε W ≫ W.map one.hom ≫ (iso 0).hom = 𝟙 (𝟙_ D)
  /-- The isomorphisms `mul` lie over the unitor of the unit object. -/
  μ_comp_map_mul (a b : ℤ) : μ W _ _ ≫ W.map (mul a b).hom ≫ (iso (a + b)).hom =
    ((iso a).hom ⊗ₘ (iso b).hom) ≫ (λ_ (𝟙_ D)).hom

section Comparison

variable (W : A ⥤ D) [W.Monoidal]

/-- If `W X ≅ x` and `W K ≅ 𝟙`, then `W (X ⊗ K) ≅ x`. -/
private noncomputable def lineCmp {X K : A} {x : D} (p : W.obj X ≅ x) (k : W.obj K ≅ 𝟙_ D) :
    W.obj (X ⊗ K) ≅ x :=
  (μIso W X K).symm ≪≫ (p ⊗ᵢ k) ≪≫ ρ_ x

private theorem lineCmp_hom {X K : A} {x : D} (p : W.obj X ≅ x) (k : W.obj K ≅ 𝟙_ D) :
    (lineCmp W p k).hom = δ W X K ≫ (p.hom ⊗ₘ k.hom) ≫ (ρ_ x).hom := rfl

private theorem μ_comp_lineCmp_hom {X K : A} {x : D} (p : W.obj X ≅ x) (k : W.obj K ≅ 𝟙_ D) :
    μ W X K ≫ (lineCmp W p k).hom = (p.hom ⊗ₘ k.hom) ≫ (ρ_ x).hom := by
  rw [lineCmp_hom, μ_δ_assoc]

/-- The comparison for `𝟙_ A ⊗ K`, composed with the left unitor of `K`. -/
private theorem map_leftUnitor_inv_comp_lineCmp_hom {K : A} {x : D} (p : W.obj (𝟙_ A) ≅ x)
    (φ : 𝟙_ D ⟶ x) (hp : p.hom = η W ≫ φ) (k : W.obj K ≅ 𝟙_ D) :
    W.map (λ_ K).inv ≫ (lineCmp W p k).hom = k.hom ≫ φ := by
  rw [lineCmp_hom, map_leftUnitor_inv, hp]
  simp only [Category.assoc, μ_δ_assoc]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, ε_η_assoc, Category.id_comp, tensorHom_def',
    Category.assoc, rightUnitor_naturality, ← unitors_equal, leftUnitor_naturality_assoc,
    Iso.inv_hom_id_assoc]

/-- The comparisons and a morphism of `A` whose value under `W` ends at the unit object. -/
private theorem map_whiskerRight_comp_comp_hom {P K L M : A} {y : D} (p : W.obj P ≅ y)
    (k : W.obj K ≅ 𝟙_ D) (l : W.obj L ≅ 𝟙_ D) (m : W.obj M ≅ 𝟙_ D) (t : P ⟶ L) (g : L ⊗ K ⟶ M)
    (ψ : y ⟶ 𝟙_ D)
    (hg : μ W L K ≫ W.map g ≫ m.hom = (l.hom ⊗ₘ k.hom) ≫ (λ_ (𝟙_ D)).hom)
    (ht : W.map t ≫ l.hom = p.hom ≫ ψ) :
    W.map (t ▷ K ≫ g) ≫ m.hom = (lineCmp W p k).hom ≫ ψ := by
  rw [← cancel_epi (μ W P K), W.map_comp, Category.assoc, ← μ_natural_left_assoc, hg,
    ← Category.assoc (μ W P K), μ_comp_lineCmp_hom, Category.assoc, ← rightUnitor_naturality,
    ← unitors_equal, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, ht, Category.id_comp, Category.comp_id]

/-- The comparisons and a morphism of `A` whose value under `W` starts at the unit object. -/
private theorem map_inv_comp_whiskerRight_comp_hom {P K L M : A} {y : D} (p : W.obj P ≅ y)
    (k : W.obj K ≅ 𝟙_ D) (l : W.obj L ≅ 𝟙_ D) (m : W.obj M ≅ 𝟙_ D) (t : L ⟶ P) (g : L ⊗ K ≅ M)
    (ψ : 𝟙_ D ⟶ y)
    (hg : μ W L K ≫ W.map g.hom ≫ m.hom = (l.hom ⊗ₘ k.hom) ≫ (λ_ (𝟙_ D)).hom)
    (ht : W.map t ≫ p.hom = l.hom ≫ ψ) :
    W.map (g.inv ≫ t ▷ K) ≫ (lineCmp W p k).hom = m.hom ≫ ψ := by
  rw [← cancel_epi (W.map g.hom), ← W.map_comp_assoc, Iso.hom_inv_id_assoc,
    ← cancel_epi (μ W L K), ← μ_natural_left_assoc, μ_comp_lineCmp_hom, reassoc_of% hg,
    unitors_equal, ← rightUnitor_naturality, ← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, ht, Category.id_comp,
    Category.comp_id]

variable [BraidedCategory A] [BraidedCategory D]

/-- The comparison is compatible with tensor products, after exchanging the two inner factors. -/
private theorem μ_comp_map_tensorμ_comp_lineCmp_hom (W : A ⥤ D) [W.Braided] {X Y Z K L M : A}
    {x y z : D} (p : W.obj X ≅ x) (q : W.obj Y ≅ y) (r : W.obj Z ≅ z) (k : W.obj K ≅ 𝟙_ D)
    (l : W.obj L ≅ 𝟙_ D) (m : W.obj M ≅ 𝟙_ D) (f : X ⊗ Y ⟶ Z) (g : K ⊗ L ⟶ M) (φ : x ⊗ y ⟶ z)
    (hf : μ W X Y ≫ W.map f ≫ r.hom = (p.hom ⊗ₘ q.hom) ≫ φ)
    (hg : μ W K L ≫ W.map g ≫ m.hom = (k.hom ⊗ₘ l.hom) ≫ (λ_ (𝟙_ D)).hom) :
    μ W (X ⊗ K) (Y ⊗ L) ≫ W.map (tensorμ X K Y L ≫ (f ⊗ₘ g)) ≫ (lineCmp W r m).hom =
      ((lineCmp W p k).hom ⊗ₘ (lineCmp W q l).hom) ≫ φ := by
  have h₁ : (μ W X K ⊗ₘ μ W Y L) ≫ μ W (X ⊗ K) (Y ⊗ L) ≫ W.map (tensorμ X K Y L ≫ (f ⊗ₘ g)) ≫
      (lineCmp W r m).hom = tensorμ (W.obj X) (W.obj K) (W.obj Y) (W.obj L) ≫
        (((p.hom ⊗ₘ q.hom) ≫ φ) ⊗ₘ ((k.hom ⊗ₘ l.hom) ≫ (λ_ (𝟙_ D)).hom)) ≫ (ρ_ z).hom := by
    rw [W.map_comp, Category.assoc, ← tensorμ_comp_μ_tensorHom_μ_comp_μ_assoc, ← μ_natural_assoc,
      μ_comp_lineCmp_hom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, ← hf,
      ← hg, Category.assoc, Category.assoc]
  have h₂ : (μ W X K ⊗ₘ μ W Y L) ≫ ((lineCmp W p k).hom ⊗ₘ (lineCmp W q l).hom) ≫ φ =
      ((p.hom ⊗ₘ k.hom) ⊗ₘ (q.hom ⊗ₘ l.hom)) ≫ ((ρ_ x).hom ⊗ₘ (ρ_ y).hom) ≫ φ := by
    rw [tensorHom_comp_tensorHom_assoc, μ_comp_lineCmp_hom, μ_comp_lineCmp_hom,
      ← tensorHom_comp_tensorHom, Category.assoc]
  rw [← cancel_epi (μ W X K ⊗ₘ μ W Y L), h₁, h₂, rightUnitor_monoidal]
  simp only [Category.assoc]
  rw [tensorμ_natural_assoc, ← rightUnitor_naturality φ]
  simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Category.comp_id]

end Comparison

variable {R : Type u} [CommRing R] {δ : R}

section Powers

variable (W : A ⥤ D) [W.Monoidal] (G : TLCat R δ ⥤ D) [G.Monoidal] {V : A}
  (e : G.obj (TLCat.of 1) ≅ W.obj V)

/-- The comparison `W (V^⊗n) ≅ G (of n)` given by one for `n = 1`. -/
private noncomputable def powCmp (n : ℕ) : W.obj (tensorPow V n) ≅ G.obj (TLCat.of n) :=
  W.mapTensorPowIso V n ≪≫ tensorPowMapIso e.symm n ≪≫ (TLCat.mapObjIso G n).symm

private theorem powCmp_hom (n : ℕ) : (powCmp W G e n).hom =
    (W.mapTensorPowIso V n).hom ≫ tensorPowMap e.inv n ≫ (TLCat.mapObjIso G n).inv := by
  simp [powCmp]

private theorem map_eqToHom_comp_powCmp_hom {n m : ℕ} (h : n = m) :
    W.map (eqToHom (congrArg (tensorPow V) h)) ≫ (powCmp W G e m).hom =
      (powCmp W G e n).hom ≫ G.map (eqToHom (congrArg TLCat.of h)) := by
  subst h
  simp

private theorem μ_comp_powCmp_hom (n m : ℕ) :
    μ W (tensorPow V n) (tensorPow V m) ≫ W.map ((tensorPowAddIso V n m).hom ≫
        eqToHom (congrArg (tensorPow V) (Nat.add_comm m n))) ≫ (powCmp W G e (n + m)).hom =
      ((powCmp W G e n).hom ⊗ₘ (powCmp W G e m).hom) ≫ μ G (TLCat.of n) (TLCat.of m) := by
  rw [W.map_comp, Category.assoc, map_eqToHom_comp_powCmp_hom W G e (Nat.add_comm m n),
    powCmp_hom, powCmp_hom, powCmp_hom]
  simp only [Category.assoc]
  rw [W.μ_comp_map_tensorPowAddIso_hom_comp_mapTensorPowIso_hom_assoc,
    ← tensorPowAddIso_hom_naturality_assoc, TLCat.tensorPowAddIso_hom_comp_mapObjIso_inv,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc]

private theorem powCmp_zero_hom : (powCmp W G e 0).hom = η W ≫ ε G := by
  rw [powCmp_hom]
  simp

private theorem powCmp_two_hom : (powCmp W G e 2).hom =
    W.map (tensorPowTwoIso V).hom ≫ Functor.OplaxMonoidal.δ W V V ≫ (e.inv ⊗ₘ e.inv) ≫
      μ G (TLCat.of 1) (TLCat.of 1) := by
  rw [powCmp_hom, TLCat.mapObjIso_two_inv, tensorPowMap_two_comp_tensorPowTwoIso_hom_assoc,
    W.mapTensorPowIso_two_hom_comp_tensorPowTwoIso_hom_assoc]

end Powers

/-- The input of `TauCeti.TLDetCat.PowerData.liftData`: an object `V` of `A` over the value of
`G : TLCat R δ ⥤ D` at one point, lines `L a`, and morphisms `V ⊗ V ⟶ L 1` and `L 1 ⟶ V ⊗ V` over
the values of `G` on the cap and the cup. For `W` braided, `liftData` constructs lifting data
(`TauCeti.TLDetCat.LiftData`) from it. These give a functor `TLDetCat R δ ⥤ A` over `G`, by
`TauCeti.TLDetCat.LiftData.functor`, when moreover `W` is faithful and `G` and `W` are linear. -/
structure PowerData (G : TLCat R δ ⥤ D) [G.Monoidal] (W : A ⥤ D) [W.Monoidal] extends
    Lines W where
  /-- The generating object `V`. -/
  gen : A
  /-- `V` lies over the value of `G` at one point. -/
  genIso : G.obj (TLCat.of 1) ≅ W.obj gen
  /-- The morphism `V ⊗ V ⟶ L 1` over the value of `G` on the cap. -/
  cap : gen ⊗ gen ⟶ obj 1
  /-- The morphism `L 1 ⟶ V ⊗ V` over the value of `G` on the cup. -/
  cup : obj 1 ⟶ gen ⊗ gen
  /-- `cap` lies over the value of `G` on the cap, by `genIso` and `iso 1`. -/
  map_cap : W.map cap ≫ (iso 1).hom = Functor.OplaxMonoidal.δ W gen gen ≫
    (genIso.inv ⊗ₘ genIso.inv) ≫
    μ G (TLCat.of 1) (TLCat.of 1) ≫ G.map (ε_ (TLCat.of 1) (TLCat.of 1)) ≫ η G
  /-- `cup` lies over the value of `G` on the cup, by `genIso` and `iso 1`. -/
  map_cup : (iso 1).inv ≫ W.map cup = ε G ≫ G.map (η_ (TLCat.of 1) (TLCat.of 1)) ≫
    Functor.OplaxMonoidal.δ G (TLCat.of 1) (TLCat.of 1) ≫ (genIso.hom ⊗ₘ genIso.hom) ≫ μ W gen gen

namespace PowerData

variable {G : TLCat R δ ⥤ D} [G.Monoidal] {W : A ⥤ D}

section

variable [W.Monoidal] (P : PowerData G W)

private theorem map_eqToHom_comp_iso_hom {a b : ℤ} (h : a = b) :
    W.map (eqToHom (congrArg P.obj h)) ≫ (P.iso b).hom = (P.iso a).hom := by
  subst h
  simp

private theorem μ_comp_map_mul_eqToHom {a b c : ℤ} (h : a + b = c) :
    μ W _ _ ≫ W.map ((P.mul a b).hom ≫ eqToHom (congrArg P.obj h)) ≫ (P.iso c).hom =
      ((P.iso a).hom ⊗ₘ (P.iso b).hom) ≫ (λ_ (𝟙_ D)).hom := by
  rw [W.map_comp, Category.assoc, P.map_eqToHom_comp_iso_hom h, P.μ_comp_map_mul]

/-- The object `V^⊗n ⊗ L a` lies over the value of `G` on `of n`. -/
private noncomputable def cmp (n : ℕ) (a : ℤ) :
    W.obj (tensorPow P.gen n ⊗ P.obj a) ≅ G.obj (TLCat.of n) :=
  lineCmp W (powCmp W G P.genIso n) (P.iso a)

private theorem cmp_hom (n : ℕ) (a : ℤ) : (P.cmp n a).hom =
    Functor.OplaxMonoidal.δ W (tensorPow P.gen n) (P.obj a) ≫ (((W.mapTensorPowIso P.gen n).hom ≫
      tensorPowMap P.genIso.inv n ≫ (TLCat.mapObjIso G n).inv) ⊗ₘ (P.iso a).hom) ≫
        (ρ_ (G.obj (TLCat.of n))).hom := by
  rw [cmp, lineCmp_hom, powCmp_hom]

private theorem map_leftUnitor_inv_comp_cmp_hom (a : ℤ) :
    W.map (λ_ (P.obj a)).inv ≫ (P.cmp 0 a).hom = (P.iso a).hom ≫ ε G := by
  rw [cmp]
  exact map_leftUnitor_inv_comp_lineCmp_hom W _ _ (powCmp_zero_hom W G P.genIso) _

/-- The cap `V^⊗2 ⊗ L a ⟶ V^⊗0 ⊗ L b` for `1 + a = b`. -/
private noncomputable def capHom {a b : ℤ} (h : 1 + a = b) :
    tensorPow P.gen 2 ⊗ P.obj a ⟶ tensorPow P.gen 0 ⊗ P.obj b :=
  (((tensorPowTwoIso P.gen).hom ≫ P.cap) ▷ P.obj a ≫ (P.mul 1 a).hom ≫ eqToHom (congrArg P.obj h)) ≫
    (λ_ (P.obj b)).inv

/-- The cup `V^⊗0 ⊗ L b ⟶ V^⊗2 ⊗ L a` for `1 + a = b`. -/
private noncomputable def cupHom {a b : ℤ} (h : 1 + a = b) :
    tensorPow P.gen 0 ⊗ P.obj b ⟶ tensorPow P.gen 2 ⊗ P.obj a :=
  (λ_ (P.obj b)).hom ≫ (P.mul 1 a ≪≫ eqToIso (congrArg P.obj h)).inv ≫
    (P.cup ≫ (tensorPowTwoIso P.gen).inv) ▷ P.obj a

private theorem map_capHom {a b : ℤ} (h : 1 + a = b) :
    W.map (P.capHom h) = (P.cmp 2 a).hom ≫ G.map TLCat.cap ≫ (P.cmp 0 b).inv := by
  have ht : W.map ((tensorPowTwoIso P.gen).hom ≫ P.cap) ≫ (P.iso 1).hom =
      (powCmp W G P.genIso 2).hom ≫ G.map (ε_ (TLCat.of 1) (TLCat.of 1)) ≫ η G := by
    rw [W.map_comp, Category.assoc, P.map_cap, powCmp_two_hom]
    simp only [Category.assoc]
  rw [← Category.assoc, Iso.eq_comp_inv, ← TLCat.evaluation_one, capHom, W.map_comp,
    Category.assoc, P.map_leftUnitor_inv_comp_cmp_hom, ← Category.assoc,
    map_whiskerRight_comp_comp_hom W _ (P.iso a) (P.iso 1) (P.iso b) _ _ _
    (P.μ_comp_map_mul_eqToHom h) ht, Category.assoc, Category.assoc, η_ε, Category.comp_id, ← cmp]

private theorem map_cupHom {a b : ℤ} (h : 1 + a = b) :
    W.map (P.cupHom h) = (P.cmp 0 b).hom ≫ G.map TLCat.cup ≫ (P.cmp 2 a).inv := by
  have ht : W.map (P.cup ≫ (tensorPowTwoIso P.gen).inv) ≫ (powCmp W G P.genIso 2).hom =
      (P.iso 1).hom ≫ ε G ≫ G.map (η_ (TLCat.of 1) (TLCat.of 1)) := by
    rw [← Iso.inv_comp_eq, powCmp_two_hom, ← W.map_comp_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, reassoc_of% P.map_cup, μ_δ_assoc,
      tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, id_tensorHom_id, Category.id_comp, δ_μ,
      Category.comp_id]
  have hc := map_inv_comp_whiskerRight_comp_hom W (powCmp W G P.genIso 2) (P.iso a) (P.iso 1)
    (P.iso b) (P.cup ≫ (tensorPowTwoIso P.gen).inv) (P.mul 1 a ≪≫ eqToIso (congrArg P.obj h)) _
    (P.μ_comp_map_mul_eqToHom h) ht
  have h0 : (P.cmp 0 b).hom = W.map (λ_ (P.obj b)).hom ≫ (P.iso b).hom ≫ ε G := by
    rw [← P.map_leftUnitor_inv_comp_cmp_hom b, ← W.map_comp_assoc, Iso.hom_inv_id, W.map_id,
      Category.id_comp]
  rw [← cmp] at hc
  rw [← Category.assoc, Iso.eq_comp_inv, ← TLCat.coevaluation_one, cupHom, W.map_comp,
    Category.assoc, h0, Category.assoc, Category.assoc, hc]

/-- The unit comparison, for a degree `a` equal to `0`. -/
private noncomputable def unitIso {a : ℤ} (h : 0 = a) : 𝟙_ A ≅ tensorPow P.gen 0 ⊗ P.obj a :=
  (P.one ≪≫ eqToIso (congrArg P.obj h)) ≪≫ (λ_ (P.obj a)).symm

private theorem unitIso_hom {a : ℤ} (h : 0 = a) : (P.unitIso h).hom =
    P.one.hom ≫ (λ_ (P.obj 0)).inv ≫ eqToHom (congrArg (𝟙_ A ⊗ P.obj ·) h) := by
  subst h
  simp [unitIso]

private theorem ε_comp_map_unitIso_hom {a : ℤ} (h : 0 = a) :
    ε W ≫ W.map (P.unitIso h).hom ≫ (P.cmp 0 a).hom = ε G := by
  rw [unitIso, Iso.trans_hom, W.map_comp, Iso.symm_hom, Category.assoc,
    P.map_leftUnitor_inv_comp_cmp_hom, Iso.trans_hom, eqToIso.hom, W.map_comp, Category.assoc,
    reassoc_of% P.map_eqToHom_comp_iso_hom h, reassoc_of% P.ε_comp_map_one]

end

variable [W.Monoidal] in
/-- `PowerData` from a self-dual object `S` of `D` with `S ≅ W V`, on whose self-duality `G` sends
that of one point, and morphisms `V ⊗ V ⟶ L 1` and `L 1 ⟶ V ⊗ V` over its evaluation and
coevaluation. -/
@[expose, simps toLines gen genIso cap cup]
def ofSelfDuality (L : Lines W) (V : A) {S : D} [ExactPairing S S]
    (e : G.obj (TLCat.of 1) ≅ S) (he : SendsSelfDuality G S e) (p : S ≅ W.obj V)
    (cap : V ⊗ V ⟶ L.obj 1) (cup : L.obj 1 ⟶ V ⊗ V)
    (hcap : W.map cap ≫ (L.iso 1).hom =
      Functor.OplaxMonoidal.δ W V V ≫ (p.inv ⊗ₘ p.inv) ≫ ε_ S S)
    (hcup : (L.iso 1).inv ≫ W.map cup = η_ S S ≫ (p.hom ⊗ₘ p.hom) ≫ μ W V V) :
    PowerData G W where
  toLines := L
  gen := V
  genIso := e ≪≫ p
  cap := cap
  cup := cup
  map_cap := by
    rw [hcap, ← he.evaluation, Iso.trans_inv, tensorHom_comp_tensorHom_assoc]
  map_cup := by
    have h : (e.inv ⊗ₘ e.inv) ≫ ((e ≪≫ p).hom ⊗ₘ (e ≪≫ p).hom) = p.hom ⊗ₘ p.hom := by
      rw [tensorHom_comp_tensorHom, Iso.trans_hom, Iso.inv_hom_id_assoc]
    rw [hcup, reassoc_of% he.coevaluation, Functor.Monoidal.μ_δ_assoc, reassoc_of% h]

variable [BraidedCategory A] [BraidedCategory D] [W.Braided] (P : PowerData G W)

-- In the definitions and proofs below the number of strands changes by definition:
-- `(X ⊗ Y).strands` reduces to `X.strands + Y.strands`, `(𝟙_ _).strands` to `0` and
-- `(mk n a).strands` to `n`; see `strands_tensorObj`, `strands_tensorUnit` and `strands_mk`. Also
-- `(forget R δ).obj X` is `TLCat.of X.strands` by definition (`forget_obj`). The exponent of the
-- determinant does not reduce in this way, so only `detExponent` needs a transport.

/-- The tensor comparison: exchange the two inner factors, then multiply powers and lines. -/
private noncomputable def tensorIso (X Y : TLDetCat R δ) :
    (tensorPow P.gen X.strands ⊗ P.obj X.detExponent) ⊗
        (tensorPow P.gen Y.strands ⊗ P.obj Y.detExponent) ≅
      tensorPow P.gen (X ⊗ Y).strands ⊗ P.obj (X ⊗ Y).detExponent :=
  μIso (tensor A) (tensorPow P.gen X.strands, P.obj X.detExponent)
    (tensorPow P.gen Y.strands, P.obj Y.detExponent) ≪≫
  ((tensorPowAddIso P.gen X.strands Y.strands ≪≫
      eqToIso (congrArg (tensorPow P.gen) (Nat.add_comm Y.strands X.strands))) ⊗ᵢ
    (P.mul X.detExponent Y.detExponent ≪≫
      eqToIso (congrArg P.obj (detExponent_tensorObj X Y).symm)))

private theorem tensorIso_hom (X Y : TLDetCat R δ) : (P.tensorIso X Y).hom =
    tensorμ (tensorPow P.gen X.strands) (P.obj X.detExponent) (tensorPow P.gen Y.strands)
        (P.obj Y.detExponent) ≫
      (((tensorPowAddIso P.gen X.strands Y.strands).hom ≫
          eqToHom (congrArg (tensorPow P.gen) (Nat.add_comm Y.strands X.strands))) ⊗ₘ
        ((P.mul X.detExponent Y.detExponent).hom ≫
          eqToHom (congrArg P.obj (detExponent_tensorObj X Y).symm))) := rfl

private theorem μ_comp_map_tensorIso_hom (X Y : TLDetCat R δ) :
    μ W _ _ ≫ W.map (P.tensorIso X Y).hom ≫
        (P.cmp (X.strands + Y.strands) (X ⊗ Y).detExponent).hom =
      ((P.cmp X.strands X.detExponent).hom ⊗ₘ (P.cmp Y.strands Y.detExponent).hom) ≫
        μ G (TLCat.of X.strands) (TLCat.of Y.strands) := by
  rw [tensorIso_hom, cmp, cmp, cmp]
  exact μ_comp_map_tensorμ_comp_lineCmp_hom W _ _ _ _ _ _ _ _ _
    (μ_comp_powCmp_hom W G P.genIso X.strands Y.strands)
    (P.μ_comp_map_mul_eqToHom (detExponent_tensorObj X Y).symm)

/-- **The lifting data given by an object and lines**, for a braided functor `W`. The value at
`(n, a)` is `V^⊗n ⊗ L a`. -/
noncomputable def liftData : LiftData R δ G W where
  obj X := tensorPow P.gen X.strands ⊗ P.obj X.detExponent
  iso X := P.cmp X.strands X.detExponent
  unitIso := P.unitIso detExponent_tensorUnit.symm
  tensorIso := P.tensorIso
  unitIso_comp := by
    have hε : ε (forget R δ ⋙ G) = ε G := by simp
    rw [hε]
    exact P.ε_comp_map_unitIso_hom detExponent_tensorUnit.symm
  tensorIso_comp X Y := by
    have hμ : μ (forget R δ ⋙ G) X Y = μ G _ _ := by simp
    rw [hμ]
    exact P.μ_comp_map_tensorIso_hom X Y
  cap := P.capHom (by simp)
  cup := P.cupHom (by simp)
  map_cap := P.map_capHom _
  map_cup := P.map_cupHom _

/-- The value at `(n, a)` is `V^⊗n ⊗ L a`. -/
theorem liftData_obj (X : TLDetCat R δ) :
    P.liftData.obj X = (tensorPow P.gen X.strands ⊗ P.obj X.detExponent) := (rfl)

/-- The isomorphism of `W (V^⊗n ⊗ L a)` with `G (of n)`: the comparison of `W` with tensor powers
and `genIso` on `V^⊗n`, and `iso` on `L a`. -/
theorem liftData_iso_hom (X : TLDetCat R δ) :
    (P.liftData.iso X).hom = eqToHom (congrArg W.obj (P.liftData_obj X)) ≫
      Functor.OplaxMonoidal.δ W (tensorPow P.gen X.strands) (P.obj X.detExponent) ≫
        (((W.mapTensorPowIso P.gen X.strands).hom ≫ tensorPowMap P.genIso.inv X.strands ≫
          (TLCat.mapObjIso G X.strands).inv) ⊗ₘ (P.iso X.detExponent).hom) ≫
            (ρ_ (G.obj (TLCat.of X.strands))).hom :=
  -- `liftData_obj` holds by definition, so the transport is an identity.
  (P.cmp_hom X.strands X.detExponent).trans (Category.id_comp _).symm

/-- The unit comparison is `one : 𝟙_ A ≅ L 0`, followed by the inverse left unitor of `L 0`. -/
theorem liftData_unitIso_hom :
    P.liftData.unitIso.hom ≫ eqToHom (P.liftData_obj (𝟙_ (TLDetCat R δ))) =
      P.one.hom ≫ (λ_ (P.obj 0)).inv ≫
        eqToHom (by rw [strands_tensorUnit, detExponent_tensorUnit, tensorPow_zero]) :=
  -- `liftData_obj` holds by definition, so the transport on the left is an identity.
  (Category.comp_id _).trans (P.unitIso_hom detExponent_tensorUnit.symm)

/-- The tensor comparison exchanges the two inner factors of `(V^⊗n ⊗ L a) ⊗ (V^⊗m ⊗ L b)`, and then
multiplies the tensor powers and the lines. -/
theorem liftData_tensorIso_hom (X Y : TLDetCat R δ) :
    (P.liftData.tensorIso X Y).hom ≫ eqToHom (P.liftData_obj (X ⊗ Y)) =
      (eqToHom (P.liftData_obj X) ⊗ₘ eqToHom (P.liftData_obj Y)) ≫
        tensorμ (tensorPow P.gen X.strands) (P.obj X.detExponent) (tensorPow P.gen Y.strands)
            (P.obj Y.detExponent) ≫
          ((tensorPowAddIso P.gen X.strands Y.strands).hom ⊗ₘ
              (P.mul X.detExponent Y.detExponent).hom) ≫
            eqToHom (by
              rw [strands_tensorObj, detExponent_tensorObj, Nat.add_comm Y.strands X.strands]) := by
  have h := P.tensorIso_hom X Y
  rw [← tensorHom_comp_tensorHom, eqToHom_tensorHom_eqToHom] at h
  rw [eqToHom_tensorHom_eqToHom]
  -- `liftData_obj` holds by definition, so the transports along it are identities.
  exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)

private theorem liftData_cap : P.liftData.cap =
    P.capHom (a := (TLDetCat.mk 2 0 : TLDetCat R δ).detExponent)
      (b := (TLDetCat.mk 0 1 : TLDetCat R δ).detExponent) (by simp) := rfl

private theorem liftData_cup : P.liftData.cup =
    P.cupHom (a := (TLDetCat.mk 2 0 : TLDetCat R δ).detExponent)
      (b := (TLDetCat.mk 0 1 : TLDetCat R δ).detExponent) (by simp) := rfl

private theorem eqToHom_comp_capHom {a a' b b' : ℤ} (ha : a = a') (hb : b = b') (h : 1 + a = b)
    (h' : 1 + a' = b') :
    eqToHom (congrArg (tensorPow P.gen 2 ⊗ P.obj ·) ha.symm) ≫ P.capHom h ≫
      eqToHom (congrArg (tensorPow P.gen 0 ⊗ P.obj ·) hb) = P.capHom h' := by
  subst ha hb
  simp

private theorem eqToHom_comp_cupHom {a a' b b' : ℤ} (ha : a = a') (hb : b = b') (h : 1 + a = b)
    (h' : 1 + a' = b') :
    eqToHom (congrArg (tensorPow P.gen 0 ⊗ P.obj ·) hb.symm) ≫ P.cupHom h ≫
      eqToHom (congrArg (tensorPow P.gen 2 ⊗ P.obj ·) ha) = P.cupHom h' := by
  subst ha hb
  simp

/-- The value of the lifting data at `(n, a)` is `V^⊗n ⊗ L a`, as an isomorphism. -/
noncomputable def liftDataMkIso (n : ℕ) (a : ℤ) :
    P.liftData.obj (TLDetCat.mk n a) ≅ tensorPow P.gen n ⊗ P.obj a :=
  eqToIso ((P.liftData_obj _).trans (by rw [strands_mk, detExponent_mk]))

/-- `liftDataMkIso` is the transport along `liftData_obj`, `strands_mk` and `detExponent_mk`. -/
theorem liftDataMkIso_hom (n : ℕ) (a : ℤ) : (P.liftDataMkIso n a).hom =
    eqToHom ((P.liftData_obj _).trans (by rw [strands_mk, detExponent_mk])) := (rfl)

/-- The inverse of `liftDataMkIso` is the transport in the other direction. -/
theorem liftDataMkIso_inv (n : ℕ) (a : ℤ) : (P.liftDataMkIso n a).inv =
    eqToHom ((P.liftData_obj _).trans (by rw [strands_mk, detExponent_mk])).symm := (rfl)

/-- **The value on the cap** `(2, 0) ⟶ (0, 1)` is the given morphism `V ⊗ V ⟶ L 1`, tensored with
`L 0` and followed by the multiplication of lines. -/
theorem liftDataMkIso_inv_comp_cap :
    (P.liftDataMkIso 2 0).inv ≫ P.liftData.cap ≫ (P.liftDataMkIso 0 1).hom =
      (((tensorPowTwoIso P.gen).hom ≫ P.cap) ▷ P.obj 0 ≫ (P.mul 1 0).hom ≫
        eqToHom (congrArg P.obj (add_zero 1))) ≫ (λ_ (P.obj 1)).inv := by
  rw [liftDataMkIso_inv, liftDataMkIso_hom, liftData_cap, ← capHom]
  -- The objects on the left are written with `(mk 2 0).strands` and `(mk 0 1).strands`, which are
  -- `2` and `0` by definition, so `rw` does not find the left side of `eqToHom_comp_capHom`.
  exact P.eqToHom_comp_capHom (detExponent_mk 2 0) (detExponent_mk 0 1) _ (add_zero 1)

/-- **The value on the cup** `(0, 1) ⟶ (2, 0)` is the given morphism `L 1 ⟶ V ⊗ V`, tensored with
`L 0` and preceded by the inverse of the multiplication of lines. -/
theorem liftDataMkIso_inv_comp_cup :
    (P.liftDataMkIso 0 1).inv ≫ P.liftData.cup ≫ (P.liftDataMkIso 2 0).hom =
      (λ_ (P.obj 1)).hom ≫ (eqToHom (congrArg P.obj (add_zero 1).symm) ≫ (P.mul 1 0).inv) ≫
        (P.cup ≫ (tensorPowTwoIso P.gen).inv) ▷ P.obj 0 := by
  rw [liftDataMkIso_inv, liftDataMkIso_hom, liftData_cup]
  -- As for the cap, the numbers of strands on the left are `0` and `2` by definition.
  refine (P.eqToHom_comp_cupHom (detExponent_mk 2 0) (detExponent_mk 0 1) _ (add_zero 1)).trans ?_
  rw [cupHom, Iso.trans_inv, eqToIso.inv]

/-- Let `W` be braided, faithful and linear, and `G` linear. The functor given by an object and
lines is full if `G` is full and `A` has no nonzero morphisms between the objects `V^⊗n ⊗ L a` of
different degrees `n + 2 * a`. -/
theorem full_functor [Preadditive A] [Preadditive D] [Linear R A] [Linear R D] [G.Additive]
    [G.Linear R] [W.Additive] [W.Linear R] [W.Faithful] [G.Full]
    (h : ∀ X Y : TLDetCat R δ, X.obj.deg ≠ Y.obj.deg →
      ∀ g : tensorPow P.gen X.strands ⊗ P.obj X.detExponent ⟶
          tensorPow P.gen Y.strands ⊗ P.obj Y.detExponent,
        g = 0) :
    P.liftData.functor.Full :=
  P.liftData.full_functor h

end PowerData

end TauCeti.TLDetCat
