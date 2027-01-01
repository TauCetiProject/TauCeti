/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Basic
public import Mathlib.CategoryTheory.EssentialImage
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.Intertwining

/-!
# The category of matrix difference systems

The objects are invertible system matrices of all finite sizes, including zero. Morphisms
are rectangular matrices satisfying the horizontal equation, so that composition is ordinary
matrix multiplication. Isomorphisms are the horizontal matrices with two-sided inverses, and an
isomorphism with matrix `H` relates `A` to `σ(H) A H⁻¹`. Every invertible matrix `G` gives the
gauge transform `σ(G) A G⁻¹` of `A`, isomorphic to `A`, with determinant
`σ (det G) * det A * (det G)⁻¹`. Gauging by `1` is trivial and gauging by `G` then `H` is gauging
by `H * G`, compatibly with the gauge isomorphisms. Gauging `A` by itself gives `σ(A)`, so `A` is
isomorphic to all its iterates `σⁿ(A)`.
Realization on coordinate modules is fully faithful. A basis of a
linearized module identifies it with the realization of its system matrix. Over a field this
gives an equivalence with the full subcategory of finite-dimensional linearized modules.

The horizontal equation follows J. Sauloy, *Galois theory of fuchsian q-difference equations*,
§1.1.2.
-/

public section

noncomputable section

open CategoryTheory Module Matrix

universe u

namespace TauCeti

/-- A system `σ(Y) = A Y` of finite size over a ring with a specified endomorphism. -/
@[ext] structure MatrixDifferenceSystem {R : Type u} [Semiring R] (σ : R →+* R) where
  /-- The number of coordinates in the system. -/
  size : ℕ
  /-- The invertible coefficient matrix in the equation `σ(Y) = A Y`. -/
  matrix : GL (Fin size) R

namespace MatrixDifferenceSystem

section Semiring

variable {R : Type u} [Semiring R] {σ : R →+* R}

/-- Horizontal matrices from `A` to `B`, with target indices on the rows. -/
abbrev Hom (A B : MatrixDifferenceSystem σ) :=
  {H : Matrix (Fin B.size) (Fin A.size) R // H.map σ * A.matrix.val = B.matrix.val * H}

instance : Category (MatrixDifferenceSystem σ) where
  Hom := Hom
  id A := ⟨1, by simp [Matrix.map_one _ (map_zero σ) (map_one σ)]⟩
  comp f g := ⟨g.val * f.val, by
    rw [Matrix.map_mul, Matrix.mul_assoc, f.property, ← Matrix.mul_assoc, g.property,
      Matrix.mul_assoc]⟩
  id_comp _ := Subtype.ext (Matrix.mul_one _)
  comp_id _ := Subtype.ext (Matrix.one_mul _)
  assoc _ _ _ := Subtype.ext (Matrix.mul_assoc _ _ _).symm

/-- A horizontal matrix defines a morphism between the corresponding systems. -/
def homMk {A B : MatrixDifferenceSystem σ} (H : Matrix (Fin B.size) (Fin A.size) R)
    (h : H.map σ * A.matrix.val = B.matrix.val * H) : A ⟶ B := ⟨H, h⟩

@[simp] theorem homMk_val {A B : MatrixDifferenceSystem σ}
    (H : Matrix (Fin B.size) (Fin A.size) R) (h) : (homMk (A := A) (B := B) H h).val = H := (rfl)

/-- Two horizontal morphisms agree if their matrices agree. -/
@[ext] theorem hom_ext {A B : MatrixDifferenceSystem σ} {f g : A ⟶ B}
    (h : f.val = g.val) : f = g := Subtype.ext h

/-- Functors into matrix difference systems agree if their objects agree and their
transport matrices agree after identifying the endpoints. -/
theorem functor_ext {D : Type*} [Category* D] {F G : D ⥤ MatrixDifferenceSystem σ}
    (hobj : ∀ a, F.obj a = G.obj a)
    (hmap : ∀ {a b} (f : a ⟶ b), (F.map f).val ≍ (G.map f).val) : F = G := by
  refine CategoryTheory.Functor.hext hobj fun a b f ↦
    (Subtype.heq_iff_coe_heq ?_ ?_).2 (hmap f)
  · simp only [hobj]
  · have ha := hobj a
    have hb := hobj b
    generalize F.obj a = X at ha ⊢
    generalize F.obj b = Y at hb ⊢
    subst X Y
    rfl

/-- Functors into matrix difference systems agree if their arrow matrices agree after
transporting each endpoint to a common family of systems. -/
theorem functor_ext_of_eqToHom_comp_map_comp_eqToHom_val {D : Type*} [Category* D]
    {F G : D ⥤ MatrixDifferenceSystem σ} {A : D → MatrixDifferenceSystem σ}
    (hF : ∀ a, F.obj a = A a) (hG : ∀ a, G.obj a = A a)
    (hmap : ∀ {a b} (f : a ⟶ b),
      (eqToHom (hF a).symm ≫ F.map f ≫ eqToHom (hF b)).val =
        (eqToHom (hG a).symm ≫ G.map f ≫ eqToHom (hG b)).val) : F = G := by
  refine CategoryTheory.Functor.ext (fun a ↦ (hF a).trans (hG a).symm) fun a b f ↦ ?_
  have he := congrArg (fun k : A a ⟶ A b ↦ eqToHom (hF a) ≫ k ≫ eqToHom (hF b).symm)
    (hom_ext (hmap f))
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] using he

@[simp] theorem id_val (A : MatrixDifferenceSystem σ) : (𝟙 A : A ⟶ A).val = 1 := (rfl)

@[simp] theorem comp_val {A B C : MatrixDifferenceSystem σ} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).val = g.val * f.val := (rfl)

/-- The isomorphisms are exactly the gauges. A two-sided matrix inverse of a horizontal
map is automatically horizontal in the reverse direction. -/
theorem isIso_iff_exists_inverse {A B : MatrixDifferenceSystem σ} (f : A ⟶ B) :
    IsIso f ↔ ∃ G : Matrix (Fin A.size) (Fin B.size) R,
      G * f.val = 1 ∧ f.val * G = 1 := by
  constructor
  · intro hf
    exact ⟨(inv f).val, congrArg Subtype.val (IsIso.hom_inv_id f),
      congrArg Subtype.val (IsIso.inv_hom_id f)⟩
  · rintro ⟨G, hGA, hAG⟩
    exact ⟨⟨homMk G (Matrix.map_mul_eq_mul_of_mul_eq_one σ hGA hAG f.property), hom_ext hGA,
      hom_ext hAG⟩⟩

/-- An isomorphism of systems is a gauge transformation: the target matrix is `σ(H) A H⁻¹`, where
`H` is the matrix of the isomorphism and `H⁻¹` that of its inverse. -/
theorem matrix_eq_of_iso {A B : MatrixDifferenceSystem σ} (e : A ≅ B) :
    B.matrix.val = e.hom.val.map σ * A.matrix.val * e.inv.val := by
  rw [e.hom.property, Matrix.mul_assoc, ← comp_val, e.inv_hom_id, id_val, Matrix.mul_one]

/-- The matrix of `eqToHom` is the identity matrix, reindexed along the equality of sizes. -/
theorem eqToHom_val {A B : MatrixDifferenceSystem σ} (h : A = B) :
    (eqToHom h).val = (1 : Matrix (Fin A.size) (Fin A.size) R).submatrix
      (Fin.cast (congrArg size h).symm) id := by
  subst h
  ext
  rfl

/-- Transporting a morphism along equalities of its source and target systems preserves its
matrix. -/
theorem eqToHom_comp_comp_eqToHom_val {m n : ℕ}
    {A₁ A₂ : GL (Fin n) R} {B₁ B₂ : GL (Fin m) R}
    (h₁ : (⟨n, A₁⟩ : MatrixDifferenceSystem σ) = ⟨n, A₂⟩)
    (f : (⟨n, A₂⟩ : MatrixDifferenceSystem σ) ⟶ ⟨m, B₁⟩)
    (h₂ : (⟨m, B₁⟩ : MatrixDifferenceSystem σ) = ⟨m, B₂⟩) :
    (eqToHom h₁ ≫ f ≫ eqToHom h₂).val = f.val := by
  simp only [comp_val, eqToHom_val, Fin.cast_refl, Matrix.submatrix_id_id, Matrix.one_mul,
    Matrix.mul_one]

section Gauge

/-- The gauge transform `σ(G) A G⁻¹` of a system `σ(Y) = A Y` by an invertible matrix `G`:
the system satisfied by `G Y`. The body is exposed so that its size is definitionally that of
`A`, which the types of the gauge isomorphism and of further gauges rely on. -/
@[expose] def gauge (A : MatrixDifferenceSystem σ) (G : GL (Fin A.size) R) :
    MatrixDifferenceSystem σ :=
  ⟨A.size, Units.map (RingHom.mapMatrix (m := Fin A.size) σ :
    Matrix _ _ R →* Matrix _ _ R) G * A.matrix * G⁻¹⟩

@[simp] theorem gauge_size (A : MatrixDifferenceSystem σ) (G : GL (Fin A.size) R) :
    (A.gauge G).size = A.size := (rfl)

@[simp] theorem gauge_matrix (A : MatrixDifferenceSystem σ) (G : GL (Fin A.size) R) :
    (A.gauge G).matrix = Units.map (RingHom.mapMatrix (m := Fin A.size) σ :
      Matrix _ _ R →* Matrix _ _ R) G * A.matrix * G⁻¹ := (rfl)

/-- An invertible matrix `G` is an isomorphism from a system to its gauge transform by `G`. -/
def gaugeIso (A : MatrixDifferenceSystem σ) (G : GL (Fin A.size) R) : A ≅ A.gauge G :=
  -- The components have the original size since gauging preserves it by definition.
  have h : G.val.map σ * A.matrix.val =
      (Units.map (RingHom.mapMatrix (m := Fin A.size) σ :
        Matrix _ _ R →* Matrix _ _ R) G * A.matrix * G⁻¹).val * G.val := by
    simp [Units.val_mul, Matrix.mul_assoc]
  { hom := homMk G.val h
    inv := homMk (G⁻¹).val (Matrix.map_inv_mul_eq_mul_inv σ h)
    hom_inv_id := hom_ext (Units.inv_mul G)
    inv_hom_id := hom_ext (Units.mul_inv G) }

@[simp] theorem gaugeIso_hom_val (A : MatrixDifferenceSystem σ) (G : GL (Fin A.size) R) :
    (A.gaugeIso G).hom.val = G.val := (rfl)

@[simp] theorem gaugeIso_inv_val (A : MatrixDifferenceSystem σ) (G : GL (Fin A.size) R) :
    (A.gaugeIso G).inv.val = (G⁻¹).val := (rfl)

/-- Gauging by the identity matrix does not change the system. -/
@[simp] theorem gauge_one (A : MatrixDifferenceSystem σ) : A.gauge 1 = A := by
  refine MatrixDifferenceSystem.ext rfl (heq_of_eq ?_)
  -- The exposed gauge definition keeps the matrix size definitionally equal to A.size.
  change Units.map (RingHom.mapMatrix (m := Fin A.size) σ : Matrix _ _ R →* Matrix _ _ R)
    (1 : GL (Fin A.size) R) * A.matrix * 1⁻¹ = A.matrix
  simp

/-- Gauging by `G` and then by `H` is gauging by `H * G`. -/
@[simp] theorem gauge_gauge (A : MatrixDifferenceSystem σ) (G H : GL (Fin A.size) R) :
    (A.gauge G).gauge H = A.gauge (H * G) := by
  refine MatrixDifferenceSystem.ext rfl (heq_of_eq ?_)
  let e := Units.map (RingHom.mapMatrix (m := Fin A.size) σ :
    Matrix (Fin A.size) (Fin A.size) R →* Matrix (Fin A.size) (Fin A.size) R)
  -- The exposed gauge definition keeps the matrix size definitionally equal to A.size.
  change e H * (e G * A.matrix * G⁻¹) * H⁻¹ = e (H * G) * A.matrix * (H * G)⁻¹
  simp [mul_assoc]

/-- The gauge isomorphism of the identity matrix is the identity, up to `gauge_one`. -/
theorem gaugeIso_one (A : MatrixDifferenceSystem σ) :
    A.gaugeIso 1 = eqToIso A.gauge_one.symm := by
  refine Iso.ext (hom_ext ?_)
  rw [eqToIso.hom, eqToHom_val]
  -- The size of `A.gauge 1` is `A.size` by definition, so the reindexing is along `Fin.cast rfl`.
  change ((1 : GL (Fin A.size) R) : Matrix (Fin A.size) (Fin A.size) R) =
    (1 : Matrix (Fin A.size) (Fin A.size) R).submatrix (Fin.cast rfl) id
  simp

/-- Gauge isomorphisms compose: gauging by `G` and then by `H` is gauging by `H * G`, up to
`gauge_gauge`. -/
theorem gaugeIso_trans_gaugeIso (A : MatrixDifferenceSystem σ) (G H : GL (Fin A.size) R) :
    A.gaugeIso G ≪≫ (A.gauge G).gaugeIso H =
      A.gaugeIso (H * G) ≪≫ eqToIso (A.gauge_gauge G H).symm := by
  refine Iso.ext (hom_ext ?_)
  rw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, comp_val, comp_val, eqToHom_val]
  -- All sizes are `A.size` by definition, so the reindexing is along `Fin.cast rfl`.
  change H.val * G.val =
    (1 : Matrix (Fin A.size) (Fin A.size) R).submatrix (Fin.cast rfl) id * (H * G).val
  simp

/-- Gauging a system by its own matrix `A` gives the system with matrix `σ(A)`. -/
@[simp] theorem gauge_self_matrix (A : MatrixDifferenceSystem σ) :
    A.gauge A.matrix = ⟨A.size, Units.map (RingHom.mapMatrix (m := Fin A.size) σ :
      Matrix _ _ R →* Matrix _ _ R) A.matrix⟩ :=
  -- By definition, `A.gauge A.matrix` is the system with matrix `σ(A) * A * A⁻¹`.
  congrArg (MatrixDifferenceSystem.mk A.size) (mul_inv_cancel_right _ _)

/-- A system with matrix `A` is isomorphic to the systems with matrices `σⁿ(A)`. -/
theorem nonempty_iso_map_iterate {k : ℕ} (A : GL (Fin k) R) (n : ℕ) :
    Nonempty ((⟨k, A⟩ : MatrixDifferenceSystem σ) ≅
      ⟨k, (Units.map (RingHom.mapMatrix (m := Fin k) σ :
        Matrix _ _ R →* Matrix _ _ R))^[n] A⟩) := by
  induction n generalizing A with
  | zero => exact ⟨Iso.refl _⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih (Units.map (RingHom.mapMatrix (m := Fin k) σ : Matrix _ _ R →* Matrix _ _ R) A)
    rw [Function.iterate_succ_apply]
    let X : MatrixDifferenceSystem σ := ⟨k, A⟩
    exact ⟨X.gaugeIso A ≪≫ eqToIso (gauge_self_matrix X) ≪≫ e⟩

/-- Independent gauges of the source and target carry a horizontal matrix to a horizontal
matrix between the gauged systems. -/
theorem gauge_horizontal {X Y : MatrixDifferenceSystem σ} (f : X ⟶ Y)
    (G : GL (Fin X.size) R) (H : GL (Fin Y.size) R) :
    (H.val * f.val * (G⁻¹).val).map σ *
        (show GL (Fin X.size) R from (X.gauge G).matrix).val =
      (show GL (Fin Y.size) R from (Y.gauge H).matrix).val *
        (H.val * f.val * (G⁻¹).val) := by
  have h := ((X.gaugeIso G).inv ≫ f ≫ (Y.gaugeIso H).hom).property
  -- Gauging preserves the sizes of both systems.
  simpa only [comp_val, gaugeIso_inv_val, gaugeIso_hom_val] using! h

/-- Time-dependent gauge transformation `σ(γ t) * A t * (γ t)⁻¹` of a system family `A`. -/
def gaugeFamily {τ : Type*} {n : ℕ} (σ : R →+* R) (γ A : τ → GL (Fin n) R)
    (t : τ) : GL (Fin n) R :=
  ((⟨n, A t⟩ : MatrixDifferenceSystem σ).gauge (γ t)).matrix

/-- Evaluation formula for a time-dependent gauge transformation of a system family. -/
@[simp]
theorem gaugeFamily_apply {τ : Type*} {n : ℕ} (σ : R →+* R) (γ A : τ → GL (Fin n) R)
    (t : τ) :
    gaugeFamily σ γ A t = Units.map (RingHom.mapMatrix (m := Fin n) σ :
      Matrix _ _ R →* Matrix _ _ R) (γ t) * A t * (γ t)⁻¹ :=
  gauge_matrix _ _

/-- The pointwise identity gauge fixes the system family. -/
@[simp]
theorem gaugeFamily_one {τ : Type*} {n : ℕ} (σ : R →+* R) (A : τ → GL (Fin n) R) :
    gaugeFamily σ 1 A = A := by
  funext t
  simp

/-- Gauging a family by `G` and then by `H` is gauging by the pointwise product `H * G`. -/
@[simp]
theorem gaugeFamily_gaugeFamily {τ : Type*} {n : ℕ} (σ : R →+* R)
    (G H A : τ → GL (Fin n) R) :
    gaugeFamily σ H (gaugeFamily σ G A) = gaugeFamily σ (H * G) A := by
  funext t
  simp [mul_assoc]

/-- The gauge isomorphism with target expressed as a fibre of the gauged family. -/
def gaugeFamilyIso {τ : Type*} {n : ℕ} (σ : R →+* R)
    (γ A : τ → GL (Fin n) R) (t : τ) :
    (⟨n, A t⟩ : MatrixDifferenceSystem σ) ≅ ⟨n, gaugeFamily σ γ A t⟩ :=
  (⟨n, A t⟩ : MatrixDifferenceSystem σ).gaugeIso (γ t)

/-- The forward map of the gauge isomorphism at a fibre is the gauge matrix there. -/
@[simp] theorem gaugeFamilyIso_hom_val {τ : Type*} {n : ℕ} (σ : R →+* R)
    (γ A : τ → GL (Fin n) R) (t : τ) :
    (gaugeFamilyIso σ γ A t).hom.val = (γ t).val :=
  gaugeIso_hom_val _ _

/-- The inverse map of the gauge isomorphism at a fibre is the inverse gauge matrix there. -/
@[simp] theorem gaugeFamilyIso_inv_val {τ : Type*} {n : ℕ} (σ : R →+* R)
    (γ A : τ → GL (Fin n) R) (t : τ) :
    (gaugeFamilyIso σ γ A t).inv.val = ((γ t)⁻¹).val :=
  gaugeIso_inv_val _ _

section GaugeFamily

variable {τ : Type*} {n : ℕ} (σ : R →+* R) (γ A : τ → GL (Fin n) R)

/-- If `B` is horizontal from `A s` to `A t`, then `γ t * B * (γ s)⁻¹` is horizontal
between the gauged systems at `s` and `t`. -/
theorem gaugeFamily_horizontal {s t : τ} {B : Matrix (Fin n) (Fin n) R}
    (h : B.map σ * (A s).val = (A t).val * B) :
    ((γ t).val * B * ((γ s)⁻¹).val).map σ * (gaugeFamily σ γ A s).val =
      (gaugeFamily σ γ A t).val * ((γ t).val * B * ((γ s)⁻¹).val) := by
  let f : (⟨n, A s⟩ : MatrixDifferenceSystem σ) ⟶ ⟨n, A t⟩ := homMk B h
  -- Both gauged systems have size n by definition, and f has underlying matrix B.
  exact gauge_horizontal f (γ s) (γ t)

end GaugeFamily

end Gauge

end Semiring

variable {R : Type u} [CommRing R] {σ : R →+* R}

section Gauge

/-- The determinant of a gauge transform: `det (σ(G) A G⁻¹) = σ (det G) * det A * (det G)⁻¹`. -/
theorem det_gauge_matrix (A : MatrixDifferenceSystem σ) (G : GL (Fin A.size) R) :
    GeneralLinearGroup.det (A.gauge G).matrix =
      Units.map σ (GeneralLinearGroup.det G) * GeneralLinearGroup.det A.matrix *
        (GeneralLinearGroup.det G)⁻¹ := by
  -- The gauge uses `Units.map` of the entrywise map, which is `GeneralLinearGroup.map σ`.
  have hmap : Units.map (RingHom.mapMatrix (m := Fin A.size) σ : Matrix _ _ R →* Matrix _ _ R) =
      GeneralLinearGroup.map (n := Fin A.size) σ :=
    (GeneralLinearGroup.map_eq_unitsMap σ).symm
  -- The size of `A.gauge G` is `A.size` by definition; compute over `Fin A.size`.
  have h :
      GeneralLinearGroup.det (Units.map (RingHom.mapMatrix (m := Fin A.size) σ :
        Matrix _ _ R →* Matrix _ _ R) G * A.matrix * G⁻¹) =
      Units.map σ (GeneralLinearGroup.det G) * GeneralLinearGroup.det A.matrix *
        (GeneralLinearGroup.det G)⁻¹ := by
    rw [hmap, map_mul, map_mul, map_inv, GeneralLinearGroup.map_det]
  exact h

end Gauge

open FrobeniusModuleCat

/-- Realize a matrix system on its standard coordinate module. -/
@[expose] def toFrobeniusModule (A : MatrixDifferenceSystem σ) : FrobeniusModuleCat σ :=
  ofSystemMatrix σ (P := ModuleCat.of R (Fin A.size → R)) (Pi.basisFun R _) A.matrix

/-- The standard basis recovers the original system matrix from its coordinate module. -/
@[simp] theorem systemMatrix_toFrobeniusModule (A : MatrixDifferenceSystem σ) :
    A.toFrobeniusModule.systemMatrix (Pi.basisFun R _) = A.matrix :=
  systemMatrix_ofSystemMatrix σ _ _

/-- Standard coordinates identify morphisms between realizations with horizontal matrices. -/
def realizationHomEquiv (A B : MatrixDifferenceSystem σ) :
    (A.toFrobeniusModule ⟶ B.toFrobeniusModule) ≃ (A ⟶ B) :=
  (homEquivMatrix (Pi.basisFun R _) (Pi.basisFun R _)).trans
    (Equiv.subtypeEquivRight fun _ ↦ by simp only [systemMatrix_toFrobeniusModule])

/-- The horizontal matrix of a realized morphism is its matrix in the standard bases. -/
@[simp] theorem realizationHomEquiv_apply_val {A B : MatrixDifferenceSystem σ}
    (f : A.toFrobeniusModule ⟶ B.toFrobeniusModule) :
    (realizationHomEquiv A B f).val =
      LinearMap.toMatrix (Pi.basisFun R _) (Pi.basisFun R _) f.hom.f.hom := by
  rw [realizationHomEquiv, Equiv.trans_apply, Equiv.subtypeEquivRight_apply]
  exact homEquivMatrix_apply (Pi.basisFun R _) (Pi.basisFun R _) f

/-- The inverse coordinate equivalence sends a horizontal matrix to its linear map on columns. -/
theorem realizationHomEquiv_symm_apply_hom_f_hom
    {A B : MatrixDifferenceSystem σ} (f : A ⟶ B) :
    ((realizationHomEquiv A B).symm f).hom.f.hom = f.val.mulVecLin := by
  rw [realizationHomEquiv, Equiv.symm_trans_apply, Equiv.subtypeEquivRight_symm_apply]
  refine (homEquivMatrix_symm_apply_hom_f_hom (M := A.toFrobeniusModule)
    (N := B.toFrobeniusModule) (Pi.basisFun R _) (Pi.basisFun R _) _).trans ?_
  exact (congrArg (fun e ↦ e f.val) Matrix.toLin_eq_toLin').trans (Matrix.toLin'_apply' f.val)

/-- Realization sends a horizontal matrix to its linear map on columns. -/
@[expose] def realization (σ : R →+* R) : MatrixDifferenceSystem σ ⥤ FrobeniusModuleCat σ where
  obj A := A.toFrobeniusModule
  map {A B} := (realizationHomEquiv A B).symm
  map_id A := by
    apply FrobeniusModuleCat.hom_ext
    apply ModuleCat.hom_injective
    simp only [realizationHomEquiv_symm_apply_hom_f_hom, id_val,
      id_hom_f, ModuleCat.hom_id]
    exact Matrix.mulVecLin_one
  map_comp f g := by
    apply FrobeniusModuleCat.hom_ext
    apply ModuleCat.hom_injective
    simp only [realizationHomEquiv_symm_apply_hom_f_hom, comp_val,
      comp_hom_f, ModuleCat.hom_comp]
    exact Matrix.mulVecLin_mul g.val f.val

/-- The inverse coordinate equivalence is the map of the realization functor. -/
@[simp] theorem realizationHomEquiv_symm_apply {A B : MatrixDifferenceSystem σ} (f : A ⟶ B) :
    (realizationHomEquiv A B).symm f = (realization σ).map f := (rfl)

@[simp] theorem realization_obj (A : MatrixDifferenceSystem σ) :
    (realization σ).obj A = A.toFrobeniusModule := (rfl)

/-- The underlying linear map of a horizontal matrix acts by matrix-vector multiplication. -/
@[simp] theorem realization_map_hom_f_hom {A B : MatrixDifferenceSystem σ} (f : A ⟶ B) :
    ((realization σ).map f).hom.f.hom = f.val.mulVecLin :=
  realizationHomEquiv_symm_apply_hom_f_hom f

instance : (realization σ).Full where
  map_surjective := (realizationHomEquiv _ _).symm.surjective

instance : (realization σ).Faithful where
  map_injective h := (realizationHomEquiv _ _).symm.injective h

/-- A finite basis of a linearized module identifies it with the standard-coordinate
realization of its system matrix. -/
def realizationIso (M : FrobeniusModuleCat σ) {n : ℕ} (b : Basis (Fin n) R M.carrier) :
    (realization σ).obj ⟨n, M.systemMatrix b⟩ ≅ M := by
  let X : MatrixDifferenceSystem σ := ⟨n, M.systemMatrix b⟩
  let d : Basis (Fin n) R ((realization σ).obj X).carrier := Pi.basisFun R _
  refine isoOfSystemMatrixEq d b ?_
  -- The realization of X is definitionally its Frobenius module on the standard coordinates.
  exact congrArg Units.val (systemMatrix_toFrobeniusModule X)

@[simp] theorem realizationIso_hom_hom_f (M : FrobeniusModuleCat σ) {n : ℕ}
    (b : Basis (Fin n) R M.carrier) :
    (realizationIso M b).hom.hom.f = ((Pi.basisFun R _).equiv b (Equiv.refl _)).toModuleIso.hom :=
  isoOfSystemMatrixEq_hom_hom_f _ _ _

@[simp] theorem realizationIso_inv_hom_f (M : FrobeniusModuleCat σ) {n : ℕ}
    (b : Basis (Fin n) R M.carrier) :
    (realizationIso M b).inv.hom.f = ((Pi.basisFun R _).equiv b (Equiv.refl _)).toModuleIso.inv :=
  isoOfSystemMatrixEq_inv_hom_f _ _ _

/-- The essential image of realization consists precisely of the finite free modules,
with their given linearizations. -/
theorem essImage_realization_iff (M : FrobeniusModuleCat σ) :
    (realization σ).essImage M ↔ Module.Finite R M.carrier ∧ Module.Free R M.carrier := by
  constructor
  · rintro ⟨A, ⟨e⟩⟩
    let d : Basis (Fin A.size) R ((realization σ).obj A).carrier := Pi.basisFun R _
    let b := d.map (((forget σ).mapIso e).toLinearEquiv)
    exact ⟨Module.Finite.of_basis b, Module.Free.of_basis b⟩
  · rintro ⟨hfin, hfree⟩
    let b := (Module.Free.chooseBasis R M.carrier).reindex (Fintype.equivFin _)
    exact ⟨_, ⟨realizationIso M b⟩⟩

/-- Over a field, standard-coordinate realization is an equivalence with the full subcategory
of finite-dimensional linearized modules. For an automorphic shift these are difference modules. -/
def finiteDimensionalEquivalence {K : Type u} [Field K] (σ : K →+* K) :
    MatrixDifferenceSystem σ ≌
      ObjectProperty.FullSubcategory (fun M : FrobeniusModuleCat σ ↦ Module.Finite K M.carrier) :=
  (realization σ).toEssImage.asEquivalence.trans (ObjectProperty.fullSubcategoryCongr
    (funext fun M ↦ propext ((essImage_realization_iff M).trans
      (and_iff_left (inferInstance : Module.Free K M.carrier)))))

/-- Forgetting the dimension condition after the equivalence gives the realization functor. -/
def finiteDimensionalEquivalence.functorCompιIso {K : Type u} [Field K] (σ : K →+* K) :
    (finiteDimensionalEquivalence σ).functor ⋙
      ObjectProperty.ι (fun M : FrobeniusModuleCat σ ↦ Module.Finite K M.carrier) ≅
        realization σ :=
  -- toEssImage and fullSubcategoryCongr preserve the underlying objects and maps;
  -- the inclusion projects these out, and proof irrelevance erases the property witnesses.
  Iso.refl _

end MatrixDifferenceSystem

end TauCeti
