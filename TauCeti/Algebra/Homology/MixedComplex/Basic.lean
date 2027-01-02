/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Retract

/-!
# Mixed complexes

A mixed complex in a preadditive category `C` is a `ℤ`-graded object `M` with two operators
`b : M_n ⟶ M_{n-1}` and `B : M_n ⟶ M_{n+1}` satisfying `b² = 0`, `B² = 0` and `bB + Bb = 0` in
every integer degree. We record it as a chain complex `(M, b)` indexed by `ℤ` (`b` lowers
degree), the underlying `b`-complex, together with a family of maps `B i j : M_i ⟶ M_j` which
vanishes unless `j = i + 1`, in the style of `HomologicalComplex`. Morphisms are chain maps of
the `b`-complexes commuting with `B`. A morphism is a quasi-isomorphism when it is one of the
underlying `b`-complexes, that is, when it induces isomorphisms on `b`-homology.

Every chain complex is a mixed complex with `B = 0` (`TauCeti.MixedComplex.ofComplex`), for
instance a single object in degree `0`, or in a negative degree, which a mixed complex graded by
`ℕ` could not model.

## Main definitions

* `TauCeti.MixedComplex C`: mixed complexes in `C`, with the category structure
  `TauCeti.MixedComplex.instCategory`, which is preadditive.
* `TauCeti.MixedComplex.isoMk`: an isomorphism of mixed complexes from an isomorphism of the
  underlying `b`-complexes commuting with `B`.
* `TauCeti.MixedComplex.forget`: the faithful functor to the underlying `b`-complex.
* `TauCeti.MixedComplex.quasiIso`: the quasi-isomorphisms, those morphisms whose underlying chain
  map is a quasi-isomorphism.
* `TauCeti.MixedComplex.ofComplex`: a chain complex with `B = 0`, functorially.
* `TauCeti.MixedComplex.ofRetract`: the mixed complex on a retract `K` of the `b`-complex of `M`
  such that `B` descends along the projection `M ⟶ K`, as for the quotient of the mixed complex of a
  cyclic object by the degenerate chains.
* `TauCeti.MixedComplex.descOfSection`: descent of a morphism along a projection of mixed complexes
  whose underlying chain map has a section.

## References

* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2, p. 5.
-/

@[expose] public section

open CategoryTheory Limits

namespace TauCeti

universe v u

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- A **mixed complex** in a preadditive category `C`: a chain complex `(M, b)` indexed by `ℤ`, with
`b : M_i ⟶ M_{i-1}`, together with maps `B i j : M_i ⟶ M_j`, zero unless `j = i + 1`, such that
`B ∘ B = 0` and `b B + B b = 0` in every degree. -/
structure MixedComplex where
  /-- The underlying `b`-complex. -/
  complex : ChainComplex C ℤ
  /-- The operator `B`, raising degree by one: `B i j` is zero unless `j = i + 1`. -/
  B (i j : ℤ) : complex.X i ⟶ complex.X j
  shape_B (i j : ℤ) (h : i + 1 ≠ j) : B i j = 0 := by cat_disch
  B_B (i j l : ℤ) : B i j ≫ B j l = 0 := by cat_disch
  d_B_add_B_d (i : ℤ) :
    complex.d i (i - 1) ≫ B (i - 1) i + B i (i + 1) ≫ complex.d (i + 1) i = 0 := by cat_disch

namespace MixedComplex

variable {C}

attribute [simp, reassoc, elementwise (attr := simp)] B_B

/-- A morphism of mixed complexes: a chain map of the underlying `b`-complexes commuting with
`B`. -/
@[ext]
structure Hom (M N : MixedComplex C) where
  /-- The underlying chain map. -/
  hom : M.complex ⟶ N.complex
  comm_B (i j : ℤ) : hom.f i ≫ N.B i j = M.B i j ≫ hom.f j := by cat_disch

attribute [reassoc (attr := simp), elementwise (attr := simp)] Hom.comm_B

instance instCategory : Category (MixedComplex C) where
  Hom := Hom
  id M := { hom := 𝟙 M.complex }
  comp f g :=
    { hom := f.hom ≫ g.hom
      comm_B i j := by
        simp only [HomologicalComplex.comp_f, Category.assoc, g.comm_B, f.comm_B_assoc] }

@[ext]
lemma hom_ext {M N : MixedComplex C} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
lemma id_hom (M : MixedComplex C) : Hom.hom (𝟙 M) = 𝟙 M.complex := rfl

@[simp, reassoc]
lemma comp_hom {M N P : MixedComplex C} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

section Preadditive

variable {M N : MixedComplex C}

instance : Zero (M ⟶ N) := ⟨{ hom := 0 }⟩

instance : Add (M ⟶ N) := ⟨fun f g ↦ { hom := f.hom + g.hom }⟩

instance : Neg (M ⟶ N) := ⟨fun f ↦ { hom := -f.hom }⟩

instance : Sub (M ⟶ N) := ⟨fun f g ↦ { hom := f.hom - g.hom }⟩

instance : SMul ℕ (M ⟶ N) :=
  ⟨fun n f ↦ { hom := n • f.hom }⟩

instance : SMul ℤ (M ⟶ N) :=
  ⟨fun n f ↦ { hom := n • f.hom }⟩

@[simp]
lemma zero_hom : (0 : M ⟶ N).hom = 0 := rfl

@[simp]
lemma add_hom (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom := rfl

@[simp]
lemma neg_hom (f : M ⟶ N) : (-f).hom = -f.hom := rfl

@[simp]
lemma sub_hom (f g : M ⟶ N) : (f - g).hom = f.hom - g.hom := rfl

@[simp]
lemma nsmul_hom (n : ℕ) (f : M ⟶ N) : (n • f).hom = n • f.hom := rfl

@[simp]
lemma zsmul_hom (n : ℤ) (f : M ⟶ N) : (n • f).hom = n • f.hom := rfl

instance : AddCommGroup (M ⟶ N) :=
  Function.Injective.addCommGroup Hom.hom (fun _ _ ↦ hom_ext) zero_hom add_hom neg_hom sub_hom
    (fun f n ↦ nsmul_hom n f) (fun f n ↦ zsmul_hom n f)

/-- Mixed complexes in a preadditive category form a preadditive category, with the addition of the
underlying chain maps. -/
instance : Preadditive (MixedComplex C) where

end Preadditive

/-- An isomorphism of mixed complexes from an isomorphism of the underlying `b`-complexes
commuting with `B`. -/
@[simps]
def isoMk {M N : MixedComplex C} (e : M.complex ≅ N.complex)
    (h : ∀ i j, e.hom.f i ≫ N.B i j = M.B i j ≫ e.hom.f j) : M ≅ N where
  hom := { hom := e.hom, comm_B := h }
  inv :=
    { hom := e.inv
      comm_B i j := by
        rw [← cancel_mono (e.hom.f j)]
        simp [← h, ← HomologicalComplex.comp_f_assoc, ← HomologicalComplex.comp_f] }
  hom_inv_id := by ext : 1; simp
  inv_hom_id := by ext : 1; simp

variable (C) in
/-- The underlying `b`-complex of a mixed complex. -/
def forget : MixedComplex C ⥤ ChainComplex C ℤ where
  obj M := M.complex
  map f := f.hom

@[simp]
lemma forget_obj (M : MixedComplex C) : (forget C).obj M = M.complex := rfl

@[simp]
lemma forget_map {M N : MixedComplex C} (f : M ⟶ N) : (forget C).map f = f.hom := rfl

instance : (forget C).Faithful where
  map_injective h := hom_ext h

instance : (forget C).Additive where

/-- `b B + B b = 0`, in the form `b ≫ B = -(B ≫ b)`. -/
lemma d_B (M : MixedComplex C) (i : ℤ) :
    M.complex.d i (i - 1) ≫ M.B (i - 1) i = -(M.B i (i + 1) ≫ M.complex.d (i + 1) i) :=
  eq_neg_of_add_eq_zero_left (M.d_B_add_B_d i)

/-- `b B + B b = 0` with the indices given by equations: for `j = i - 1`, `j' = i + 1` and
`k = i`, the composite `b ≫ B` from `M_i` to `M_k` through `M_j` is minus `B ≫ b` through
`M_{j'}`. -/
lemma d_B_add_B_d_of_eq (M : MixedComplex C) {i j j' k : ℤ} (hj : j = i - 1)
    (hj' : j' = i + 1) (hk : k = i) :
    M.complex.d i j ≫ M.B j k + M.B i j' ≫ M.complex.d j' k = 0 := by
  subst hj hj' hk
  exact M.d_B_add_B_d _

/-- `b B = -B b`, for all indices with `i' = i + 1` and `j' = j + 1`. -/
lemma neg_B_comp_d (M : MixedComplex C) (i i' j j' : ℤ) (hi : i + 1 = i') (hj : j + 1 = j') :
    (-M.B i' j') ≫ M.complex.d j' j = M.complex.d i' i ≫ M.B i j := by
  by_cases h : i + 1 = j
  · obtain rfl : i' = j := by omega
    have := M.d_B_add_B_d_of_eq (i := i') (j := i) (j' := j') (k := i') (by omega) (by omega) rfl
    rw [Preadditive.neg_comp, eq_comm]
    exact eq_neg_of_add_eq_zero_left this
  · rw [M.shape_B i j h, M.shape_B i' j' (by omega), neg_zero, zero_comp, comp_zero]

/-- Transporting along an equality of indices commutes with `B`, on the source. -/
@[reassoc (attr := simp)]
lemma XIsoOfEq_hom_comp_B (M : MixedComplex C) {i j : ℤ} (h : i = j) (k : ℤ) :
    (M.complex.XIsoOfEq h).hom ≫ M.B j k = M.B i k := by
  subst h
  simp

/-- Transporting along an equality of indices commutes with `B`, on the target. -/
@[reassoc (attr := simp)]
lemma B_comp_XIsoOfEq_hom (M : MixedComplex C) (i : ℤ) {j k : ℤ} (h : j = k) :
    M.B i j ≫ (M.complex.XIsoOfEq h).hom = M.B i k := by
  subst h
  simp

section QuasiIso

variable (C) [CategoryWithHomology C]

/-- The quasi-isomorphisms of mixed complexes: the morphisms inducing isomorphisms on the homology
of the underlying `b`-complexes. -/
def quasiIso : MorphismProperty (MixedComplex C) :=
  (HomologicalComplex.quasiIso C (ComplexShape.down ℤ)).inverseImage (forget C)

variable {C}

lemma mem_quasiIso_iff {M N : MixedComplex C} (f : M ⟶ N) : quasiIso C f ↔ QuasiIso f.hom :=
  Iff.rfl

/-- A morphism of mixed complexes is a quasi-isomorphism exactly when it induces an isomorphism on
`b`-homology in every degree. -/
lemma mem_quasiIso_iff_isIso_homologyMap {M N : MixedComplex C} (f : M ⟶ N) :
    quasiIso C f ↔ ∀ i, IsIso (HomologicalComplex.homologyMap f.hom i) := by
  exact (quasiIso_iff f.hom).trans
    (forall_congr' fun i ↦ quasiIsoAt_iff_isIso_homologyMap f.hom i)

instance : (quasiIso C).IsMultiplicative := by
  dsimp only [quasiIso]
  infer_instance

instance : (quasiIso C).RespectsIso := by
  dsimp only [quasiIso]
  infer_instance

end QuasiIso

section OfComplex

variable (C) in
/-- A chain complex indexed by `ℤ`, as a mixed complex with `B = 0`. -/
def ofComplex : ChainComplex C ℤ ⥤ MixedComplex C where
  obj K := { complex := K, B _ _ := 0 }
  map f := { hom := f }

@[simp]
lemma ofComplex_obj_complex (K : ChainComplex C ℤ) : ((ofComplex C).obj K).complex = K := rfl

@[simp]
lemma ofComplex_obj_B (K : ChainComplex C ℤ) (i j : ℤ) : ((ofComplex C).obj K).B i j = 0 := rfl

@[simp]
lemma ofComplex_map_hom {K L : ChainComplex C ℤ} (f : K ⟶ L) : ((ofComplex C).map f).hom = f :=
  rfl

/-- `ofComplex` followed by `forget` is the identity. -/
lemma ofComplex_comp_forget : ofComplex C ⋙ forget C = 𝟭 _ := rfl

instance : (ofComplex C).Full where
  map_surjective f := ⟨f.hom, rfl⟩

instance : (ofComplex C).Faithful where
  map_injective h := congrArg Hom.hom h

instance : (ofComplex C).Additive where

instance [HasZeroObject C] : HasZeroObject (MixedComplex C) :=
  ((ofComplex C).map_isZero (isZero_zero _)).hasZeroObject

end OfComplex

section DescOfSection

variable {M N Q : MixedComplex C} (π : M ⟶ Q) (s : Q.complex ⟶ M.complex) (hs : s ≫ π.hom = 𝟙 _)
  (f : M ⟶ N) (hf : π.hom ≫ s ≫ f.hom = f.hom)

/-- Let `π : M ⟶ Q` be a morphism of mixed complexes and `s` a section of the underlying chain map,
which need not commute with `B`. A morphism `f` out of `M` whose underlying chain map factors
through that of `π` descends to a morphism of mixed complexes out of `Q`. -/
@[simps]
def descOfSection : Q ⟶ N where
  hom := s ≫ f.hom
  comm_B i j := by
    have hs' : s.f i ≫ π.hom.f i = 𝟙 _ := by simpa using congr($(hs).f i)
    have hf' : π.hom.f j ≫ s.f j ≫ f.hom.f j = f.hom.f j := by simpa using congr($(hf).f j)
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, f.comm_B, ← hf',
      ← π.comm_B_assoc, reassoc_of% hs', hf']

@[reassoc (attr := simp)]
lemma comp_descOfSection : π ≫ descOfSection π s hs f hf = f :=
  hom_ext (by rw [comp_hom, descOfSection_hom, hf])

end DescOfSection

section OfRetract

variable (M : MixedComplex C) {K : ChainComplex C ℤ} (r : Retract K M.complex)
  (h : ∀ i j, r.r.f i ≫ r.i.f i ≫ M.B i j ≫ r.r.f j = M.B i j ≫ r.r.f j)

/-- Let `K` be a retract of the `b`-complex of a mixed complex `M`, with inclusion `r.i` and
projection `r.r`, such that `B` followed by the projection only depends on the projection. Then `B`
descends along the projection to an operator on `K`, which makes `K` a mixed complex. -/
@[simps]
def ofRetract : MixedComplex C where
  complex := K
  B i j := r.i.f i ≫ M.B i j ≫ r.r.f j
  shape_B i j hij := by rw [M.shape_B i j hij, zero_comp, comp_zero]
  B_B i j l := by simp only [Category.assoc, h, B_B_assoc, zero_comp, comp_zero]
  d_B_add_B_d i := by
    simpa [Preadditive.comp_add, Preadditive.add_comp] using
      congr(r.i.f i ≫ $(M.d_B_add_B_d i) ≫ r.r.f i)

-- In this section, the complex underlying `M.ofRetract r h` is identified with `K`.
attribute [local implicit_reducible] ofRetract

/-- The projection of `M` onto the mixed complex `M.ofRetract r h`. -/
@[simps]
def toOfRetract : M ⟶ M.ofRetract r h where
  hom := r.r
  comm_B i j := by rw [ofRetract_B, h]

instance : Epi (M.toOfRetract r h) :=
  -- The chain map underlying the projection is `r.r` by definition (`toOfRetract_hom`).
  (forget C).epi_of_epi_map r.splitEpi.epi

variable {M} {N : MixedComplex C}

/-- A morphism out of `M` whose underlying chain map factors through the projection onto `K`
descends to `M.ofRetract r h`. -/
def ofRetractDesc (f : M ⟶ N) (hf : r.r ≫ r.i ≫ f.hom = f.hom) : M.ofRetract r h ⟶ N :=
  descOfSection (M.toOfRetract r h) r.i r.retract f hf

@[simp]
lemma ofRetractDesc_hom (f : M ⟶ N) (hf : r.r ≫ r.i ≫ f.hom = f.hom) :
    (ofRetractDesc r h f hf).hom = r.i ≫ f.hom := rfl

@[reassoc (attr := simp)]
lemma toOfRetract_ofRetractDesc (f : M ⟶ N) (hf : r.r ≫ r.i ≫ f.hom = f.hom) :
    M.toOfRetract r h ≫ ofRetractDesc r h f hf = f :=
  comp_descOfSection ..

end OfRetract

end MixedComplex

end TauCeti
