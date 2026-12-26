/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Types.Coyoneda
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import TauCeti.Algebra.DirectSum.Ring
public import TauCeti.CategoryTheory.Monoidal.Functor.Discrete
public import TauCeti.CategoryTheory.Monoidal.Scalar.Center
public import TauCeti.RingTheory.GradedAlgebra.DirectSum

/-!
# The graded central ring of a family of objects

Let `C` be a preadditive monoidal category and `M` an additive monoid. A lax monoidal functor
`φ : Discrete M ⥤ C` is a family of objects `φ m` with structure maps `φ m ⊗ φ n ⟶ φ (m + n)` and
`𝟙_ C ⟶ φ 0`. The morphisms `𝟙_ C ⟶ φ m`, for all `m`, are the homogeneous elements of a ring
`GradedCentralRing φ = ⨁ m, (𝟙_ C ⟶ φ m)`. The product of `f : 𝟙_ C ⟶ φ m` and `g : 𝟙_ C ⟶ φ n` is
`𝟙_ C ≅ 𝟙_ C ⊗ 𝟙_ C ⟶ φ m ⊗ φ n ⟶ φ (m + n)`.

The main case is a family of invertible objects of a tensor triangulated category. For the powers
of one invertible object this is Balmer's graded central ring, and for the shifts of the unit it is
the graded endomorphism ring of the unit. In a symmetric monoidal category these rings are
commutative up to a sign function
(`TauCeti.CategoryTheory.Monoidal.GradedCentralRing.Commutativity`), and their homogeneous
spectra are the targets of comparison maps from the Balmer spectrum.

A scalar `r : End (𝟙_ C)` gives an element of degree zero, which acts on the homogeneous elements by
composition. These elements are central. If the unit map `𝟙_ C ⟶ φ 0` is an isomorphism, for example
if `φ` is monoidal, they are all the elements of degree zero.

## Main declarations

* `TauCeti.GradedCentralRing φ`: the ring of the family `φ`;
* `TauCeti.GradedCentralRing.of φ m`: the inclusion of the homogeneous elements of degree `m`;
* `TauCeti.GradedCentralRing.grading φ`: its grading by `M`, with a `GradedRing` instance;
* `TauCeti.GradedCentralRing.of_mul_of'`: the product of homogeneous elements;
* `TauCeti.GradedCentralRing.scalarRingHom φ`: the ring homomorphism from the central ring
  `End (𝟙_ C)`;
* `TauCeti.GradedCentralRing.gradeZeroRingEquiv φ`: if the unit map `𝟙_ C ⟶ φ 0` is an isomorphism,
  the central ring is the degree-zero part;
* `TauCeti.GradedCentralRing.homogeneousIdeal`: the homogeneous ideal given by its homogeneous
  components;
* `TauCeti.GradedCentralRing.map F φ`: functoriality along additive lax monoidal functors.

## References

* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra of
  endomorphism rings*, Algebr. Geom. Topol. 10 (2010), Section 3.
* P. Balmer, M. Gallauer, *The geometry of permutation modules*, Invent. Math. 241 (2025),
  Definition 12.16.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open scoped DirectSum

namespace TauCeti

variable {M C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]

/-- The graded central ring of a family of objects `φ : Discrete M ⥤ C`: the direct sum of the
groups of morphisms `𝟙_ C ⟶ φ m`. It is a ring if `φ` is lax monoidal. -/
abbrev GradedCentralRing (φ : Discrete M ⥤ C) : Type _ := ⨁ m : M, (𝟙_ C ⟶ φ.obj ⟨m⟩)

namespace GradedCentralRing

/-- The inclusion of the morphisms `𝟙_ C ⟶ φ m` into the graded central ring, as the homogeneous
elements of degree `m`. -/
abbrev of [DecidableEq M] (φ : Discrete M ⥤ C) (m : M) :
    (𝟙_ C ⟶ φ.obj ⟨m⟩) →+ GradedCentralRing φ :=
  DirectSum.of (fun m : M ↦ (𝟙_ C ⟶ φ.obj ⟨m⟩)) m

section Product

omit [Preadditive C]

variable [AddMonoid M] (φ : Discrete M ⥤ C) [φ.LaxMonoidal]

/-- The product `𝟙_ C ≅ 𝟙_ C ⊗ 𝟙_ C ⟶ φ m ⊗ φ n ⟶ φ k` of `f : 𝟙_ C ⟶ φ m` and `g : 𝟙_ C ⟶ φ n`,
for `m + n = k`. -/
def homMul {m n k : M} (h : m + n = k) (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) (g : 𝟙_ C ⟶ φ.obj ⟨n⟩) :
    𝟙_ C ⟶ φ.obj ⟨k⟩ :=
  (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ φ.discreteμ h

/-- The formula that defines the product of homogeneous elements. -/
lemma homMul_def {m n k : M} (h : m + n = k) (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) (g : 𝟙_ C ⟶ φ.obj ⟨n⟩) :
    homMul φ h f g = (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ φ.discreteμ h := (rfl)

/-- The product as the composition of `f` with a map that depends on `g`. -/
lemma homMul_eq_comp_whiskerLeft {m n k : M} (h : m + n = k) (f : 𝟙_ C ⟶ φ.obj ⟨m⟩)
    (g : 𝟙_ C ⟶ φ.obj ⟨n⟩) :
    homMul φ h f g = f ≫ (ρ_ _).inv ≫ φ.obj ⟨m⟩ ◁ g ≫ φ.discreteμ h := by
  rw [homMul_def, tensorHom_def, unitors_inv_equal, Category.assoc,
    rightUnitor_inv_naturality_assoc]

/-- The product as the composition of `g` with a map that depends on `f`. -/
lemma homMul_eq_comp_whiskerRight {m n k : M} (h : m + n = k) (f : 𝟙_ C ⟶ φ.obj ⟨m⟩)
    (g : 𝟙_ C ⟶ φ.obj ⟨n⟩) :
    homMul φ h f g = g ≫ (λ_ _).inv ≫ f ▷ φ.obj ⟨n⟩ ≫ φ.discreteμ h := by
  rw [homMul_def, tensorHom_def', Category.assoc, leftUnitor_inv_naturality_assoc]

/-- The product is the structure map of the composite of `φ` with Mathlib's lax monoidal functor
`(𝟙_ C ⟶ -)` to types. -/
lemma homMul_eq_discreteμ_coyoneda {m n k : M} (h : m + n = k) (f : 𝟙_ C ⟶ φ.obj ⟨m⟩)
    (g : 𝟙_ C ⟶ φ.obj ⟨n⟩) :
    homMul φ h f g = (φ ⋙ coyoneda.obj (op (𝟙_ C))).discreteμ h (f, g) := by
  rw [homMul_def, Functor.discreteμ_comp]
  -- The structure maps of `(𝟙_ C ⟶ -)` are `(f, g) ↦ (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)` by definition;
  -- Mathlib has no lemma for them.
  exact (Category.assoc _ _ _).symm

/-- The product of homogeneous elements is associative, for arbitrary names `mn`, `np` and `k` of
the intermediate and total degrees. -/
lemma homMul_assoc {m n p mn np k : M} (hmn : m + n = mn) (hnp : n + p = np) (h : mn + p = k)
    (h' : m + np = k) (a : 𝟙_ C ⟶ φ.obj ⟨m⟩) (b : 𝟙_ C ⟶ φ.obj ⟨n⟩) (c : 𝟙_ C ⟶ φ.obj ⟨p⟩) :
    homMul φ h (homMul φ hmn a b) c = homMul φ h' a (homMul φ hnp b c) := by
  have := congr(ConcreteCategory.hom $((φ ⋙ coyoneda.obj (op (𝟙_ C))).discreteμ_associativity
    hmn hnp h h') (((a, b), c) : ((𝟙_ C ⟶ φ.obj ⟨m⟩) × (𝟙_ C ⟶ φ.obj ⟨n⟩)) × (𝟙_ C ⟶ φ.obj ⟨p⟩)))
  rw [types_comp_apply, types_comp_apply, types_comp_apply, whiskerRight_apply,
    associator_hom_apply, whiskerLeft_apply] at this
  simpa only [homMul_eq_discreteμ_coyoneda] using this

/-- Multiplying on the left by a scalar in degree zero is composition with the scalar. -/
@[simp]
lemma homMul_scalar_left (r : 𝟙_ C ⟶ 𝟙_ C) {m : M} (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) :
    homMul φ (zero_add m) (r ≫ φ.discreteε) f = r ≫ f := by
  rw [homMul_eq_comp_whiskerLeft, Category.assoc, ← homMul_eq_comp_whiskerLeft,
    homMul_eq_comp_whiskerRight, φ.discreteε_whiskerRight_comp_discreteμ, Iso.inv_hom_id,
    Category.comp_id]

/-- Multiplying on the right by a scalar in degree zero is composition with the scalar. -/
@[simp]
lemma homMul_scalar_right (r : 𝟙_ C ⟶ 𝟙_ C) {m : M} (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) :
    homMul φ (add_zero m) f (r ≫ φ.discreteε) = r ≫ f := by
  rw [homMul_eq_comp_whiskerRight, Category.assoc, ← homMul_eq_comp_whiskerRight,
    homMul_eq_comp_whiskerLeft, φ.whiskerLeft_discreteε_comp_discreteμ, Iso.inv_hom_id,
    Category.comp_id]

/-- The unit map `𝟙_ C ⟶ φ 0` is a left unit for the product. -/
@[simp]
lemma homMul_discreteε_left {m : M} (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) :
    homMul φ (zero_add m) φ.discreteε f = f := by
  simpa using homMul_scalar_left φ (𝟙 _) f

/-- The unit map `𝟙_ C ⟶ φ 0` is a right unit for the product. -/
@[simp]
lemma homMul_discreteε_right {m : M} (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) :
    homMul φ (add_zero m) f φ.discreteε = f := by
  simpa using homMul_scalar_right φ (𝟙 _) f

/-- The name of the degree of `TauCeti.GradedCentralRing.homMul` does not matter in the graded
monoid. -/
lemma gradedMonoid_mk_homMul {m n k : M} (h : m + n = k) (f : 𝟙_ C ⟶ φ.obj ⟨m⟩)
    (g : 𝟙_ C ⟶ φ.obj ⟨n⟩) :
    GradedMonoid.mk (A := fun m ↦ (𝟙_ C ⟶ φ.obj ⟨m⟩)) (m + n) (homMul φ rfl f g) =
      GradedMonoid.mk k (homMul φ h f g) := by
  subst h
  rfl

variable {D : Type*} [Category* D] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]

/-- A lax monoidal functor `F` is compatible with the products of homogeneous elements. -/
lemma homMul_map {m n k : M} (h : m + n = k) (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) (g : 𝟙_ C ⟶ φ.obj ⟨n⟩) :
    homMul (φ ⋙ F) h (Functor.LaxMonoidal.ε F ≫ F.map f) (Functor.LaxMonoidal.ε F ≫ F.map g) =
      Functor.LaxMonoidal.ε F ≫ F.map (homMul φ h f g) := by
  have h₁ := Functor.LaxMonoidal.left_unitality_inv F (𝟙_ C)
  rw [homMul_def, homMul_def, Functor.discreteμ_comp, ← tensorHom_comp_tensorHom_assoc,
    Functor.LaxMonoidal.μ_natural_assoc, tensorHom_def', F.map_comp, F.map_comp, ← h₁]
  simp

end Product

section Ring

variable [AddMonoid M] (φ : Discrete M ⥤ C) [φ.LaxMonoidal]

/-- The product of homogeneous elements is additive in the first factor. -/
lemma add_homMul {m n k : M} (h : m + n = k) (f f' : 𝟙_ C ⟶ φ.obj ⟨m⟩) (g : 𝟙_ C ⟶ φ.obj ⟨n⟩) :
    homMul φ h (f + f') g = homMul φ h f g + homMul φ h f' g := by
  simp only [homMul_eq_comp_whiskerLeft, Preadditive.add_comp]

/-- The product of homogeneous elements is additive in the second factor. -/
lemma homMul_add {m n k : M} (h : m + n = k) (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) (g g' : 𝟙_ C ⟶ φ.obj ⟨n⟩) :
    homMul φ h f (g + g') = homMul φ h f g + homMul φ h f g' := by
  simp only [homMul_eq_comp_whiskerRight, Preadditive.add_comp]

/-- The homogeneous elements of the graded central ring form a graded ring. -/
instance gRing : DirectSum.GRing fun m : M ↦ (𝟙_ C ⟶ φ.obj ⟨m⟩) :=
  DirectSum.gRingOfMul (A := fun m : M ↦ (𝟙_ C ⟶ φ.obj ⟨m⟩))
    (fun _ _ ↦ AddMonoidHom.mk' (fun f ↦ AddMonoidHom.mk' (homMul φ rfl f) (homMul_add φ rfl f))
      fun f f' ↦ AddMonoidHom.ext (add_homMul φ rfl f f'))
    φ.discreteε
    (fun f ↦ (gradedMonoid_mk_homMul φ (zero_add _) _ f).trans
      (congrArg (GradedMonoid.mk (A := fun m : M ↦ (𝟙_ C ⟶ φ.obj ⟨m⟩)) _)
        (homMul_discreteε_left φ f)))
    (fun f ↦ (gradedMonoid_mk_homMul φ (add_zero _) f _).trans
      (congrArg (GradedMonoid.mk (A := fun m : M ↦ (𝟙_ C ⟶ φ.obj ⟨m⟩)) _)
        (homMul_discreteε_right φ f)))
    (fun f g h ↦ (gradedMonoid_mk_homMul φ (add_assoc _ _ _) _ h).trans
      (congrArg (GradedMonoid.mk (A := fun m : M ↦ (𝟙_ C ⟶ φ.obj ⟨m⟩)) _)
        (homMul_assoc φ rfl rfl _ rfl f g h)))

/-- The multiplication of the graded ring of homogeneous elements is
`TauCeti.GradedCentralRing.homMul`. -/
@[simp]
lemma gMul_def {m n : M} (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) (g : 𝟙_ C ⟶ φ.obj ⟨n⟩) :
    GradedMonoid.GMul.mul (A := fun m : M ↦ (𝟙_ C ⟶ φ.obj ⟨m⟩)) f g = homMul φ rfl f g := (rfl)

/-- The unit of the graded ring of homogeneous elements is the unit map `𝟙_ C ⟶ φ 0`. -/
@[simp]
lemma gOne_def :
    GradedMonoid.GOne.one (A := fun m : M ↦ (𝟙_ C ⟶ φ.obj ⟨m⟩)) = φ.discreteε := (rfl)

/-- If `C` is an `R`-linear category, the graded central ring is a graded `R`-algebra. -/
instance gAlgebra (R : Type*) [CommSemiring R] [Linear R C] :
    DirectSum.GAlgebra R fun m : M ↦ (𝟙_ C ⟶ φ.obj ⟨m⟩) :=
  have hε (r : R) : (r • 𝟙 (𝟙_ C)) ≫ φ.discreteε = r • φ.discreteε := by simp
  have hmk {m n k : M} (h : m + n = k) (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) (g : 𝟙_ C ⟶ φ.obj ⟨n⟩) :
      GradedMonoid.mk (A := fun m : M ↦ (𝟙_ C ⟶ φ.obj ⟨m⟩)) m f * GradedMonoid.mk n g =
        GradedMonoid.mk k (homMul φ h f g) := by
    rw [GradedMonoid.mk_mul_mk, gMul_def, gradedMonoid_mk_homMul φ h]
  have hl (r : R) {m : M} (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) :
      GradedMonoid.mk (A := fun m : M ↦ (𝟙_ C ⟶ φ.obj ⟨m⟩)) 0 (r • φ.discreteε) *
        GradedMonoid.mk m f = GradedMonoid.mk m (r • f) := by
    rw [hmk (zero_add m), ← hε, homMul_scalar_left, Linear.smul_comp, Category.id_comp]
  have hr (r : R) {m : M} (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) :
      GradedMonoid.mk (A := fun m : M ↦ (𝟙_ C ⟶ φ.obj ⟨m⟩)) m f *
        GradedMonoid.mk 0 (r • φ.discreteε) = GradedMonoid.mk m (r • f) := by
    rw [hmk (add_zero m), ← hε, homMul_scalar_right, Linear.smul_comp, Category.id_comp]
  { toFun := (LinearMap.toSpanSingleton R (𝟙_ C ⟶ φ.obj ⟨0⟩) φ.discreteε).toAddMonoidHom
    map_one := by simp
    map_mul r s := by
      simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply]
      rw [← GradedMonoid.mk_mul_mk, hl, mul_smul]
    -- An element `x` of the graded monoid is `GradedMonoid.mk x.1 x.2` by definition.
    commutes r x := by
      simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply]
      exact (hl r x.2).trans (hr r x.2).symm
    smul_def r x := by
      simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply]
      exact (GradedMonoid.smul_mk (A := fun m : M ↦ (𝟙_ C ⟶ φ.obj ⟨m⟩)) r x.2).trans
        (hl r x.2).symm }

variable [DecidableEq M]

/-- The product of homogeneous elements `f` of degree `m` and `g` of degree `n`, in a degree `k`
with `m + n = k`. -/
lemma of_mul_of' {m n k : M} (h : m + n = k) (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) (g : 𝟙_ C ⟶ φ.obj ⟨n⟩) :
    of φ m f * of φ n g = of φ k (homMul φ h f g) := by
  rw [DirectSum.of_mul_of, gMul_def]
  exact DirectSum.of_eq_of_gradedMonoid_eq (gradedMonoid_mk_homMul φ h f g)

/-- The unit of the graded central ring is the unit map `𝟙_ C ⟶ φ 0`, in degree zero. -/
lemma one_def : (1 : GradedCentralRing φ) = of φ 0 φ.discreteε := (rfl)

/-- The ring homomorphism from the central ring `End (𝟙_ C)` to the graded central ring. A scalar
`r` goes to the element `𝟙_ C ⟶ 𝟙_ C ⟶ φ 0` of degree zero. -/
def scalarRingHom : End (𝟙_ C) →+* GradedCentralRing φ where
  toFun r := of φ 0 (r.asHom ≫ φ.discreteε)
  map_one' := by simp [one_def]
  map_mul' r s := by
    rw [of_mul_of' φ (zero_add 0), homMul_scalar_left, End.mul_asHom, ← Category.assoc,
      scalar_comm]
  map_zero' := by simp
  map_add' r s := by simp

/-- The element of degree zero given by a scalar. -/
lemma scalarRingHom_apply (r : End (𝟙_ C)) :
    scalarRingHom φ r = of φ 0 (r.asHom ≫ φ.discreteε) := (rfl)

/-- Scalars act on homogeneous elements by composition. -/
@[simp]
lemma scalarRingHom_mul_of (r : End (𝟙_ C)) {m : M} (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) :
    scalarRingHom φ r * of φ m f = of φ m (r.asHom ≫ f) := by
  rw [scalarRingHom_apply, of_mul_of' φ (zero_add m), homMul_scalar_left]

/-- Scalars act on homogeneous elements by composition, also from the right. -/
@[simp]
lemma of_mul_scalarRingHom (r : End (𝟙_ C)) {m : M} (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) :
    of φ m f * scalarRingHom φ r = of φ m (r.asHom ≫ f) := by
  rw [scalarRingHom_apply, of_mul_of' φ (add_zero m), homMul_scalar_right]

/-- Scalars are central in the graded central ring. -/
lemma commute_scalarRingHom (r : End (𝟙_ C)) (x : GradedCentralRing φ) :
    Commute (scalarRingHom φ r) x := by
  induction x using DirectSum.induction_on with
  | zero => exact Commute.zero_right _
  | of m f => exact (scalarRingHom_mul_of φ r f).trans (of_mul_scalarRingHom φ r f).symm
  | add x y hx hy => exact hx.add_right hy

/-- If `C` is an `R`-linear category, the structure map of the graded central ring sends `r` to the
scalar `r • 𝟙`. -/
lemma algebraMap_apply (R : Type*) [CommSemiring R] [Linear R C] (r : R) :
    algebraMap R (GradedCentralRing φ) r = scalarRingHom φ (.of (r • 𝟙 (𝟙_ C))) := by
  rw [scalarRingHom_apply, Linear.smul_comp, Category.id_comp]
  -- The structure map of `gAlgebra` is `r ↦ r • φ.discreteε` by definition.
  exact DirectSum.algebraMap_apply R (fun m : M ↦ (𝟙_ C ⟶ φ.obj ⟨m⟩)) r

/-! ### The grading -/

/-- The grading of the graded central ring: the homogeneous elements of degree `m` are the
morphisms `𝟙_ C ⟶ φ m`. This is an abbreviation for `DirectSum.summand`, so membership is described
by `DirectSum.mem_summand` and `DirectSum.of_mem_summand`. -/
abbrev grading (m : M) : Submodule ℤ (GradedCentralRing φ) :=
  DirectSum.summand ℤ (fun m : M ↦ (𝟙_ C ⟶ φ.obj ⟨m⟩)) m

noncomputable instance : GradedRing (grading φ) :=
  DirectSum.instGradedAlgebraSummand

omit [AddMonoid M] [φ.LaxMonoidal] in
/-- The morphisms `𝟙_ C ⟶ φ m` are homogeneous elements of the graded central ring. -/
lemma isHomogeneousElem_of {m : M} (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) :
    SetLike.IsHomogeneousElem (grading φ) (of φ m f) :=
  ⟨m, DirectSum.mem_summand.2 ⟨f, rfl⟩⟩

/-! ### Homogeneous ideals -/

section HomogeneousIdeal

variable {φ} {S : ∀ m : M, AddSubgroup (𝟙_ C ⟶ φ.obj ⟨m⟩)}

/-- A homogeneous ideal of the graded central ring, given by its components: a subgroup `S m` of the
group of morphisms `𝟙_ C ⟶ φ m` for each `m`, such that left multiplication by morphisms
`𝟙_ C ⟶ φ m` takes `S n` to `S (m + n)`. -/
def homogeneousIdeal (S : ∀ m : M, AddSubgroup (𝟙_ C ⟶ φ.obj ⟨m⟩))
    (hS : ∀ ⦃m n k : M⦄ (h : m + n = k) (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) ⦃g : 𝟙_ C ⟶ φ.obj ⟨n⟩⦄,
      g ∈ S n → homMul φ h f g ∈ S k) : HomogeneousIdeal (grading φ) where
  carrier := {x | ∀ m, x m ∈ S m}
  zero_mem' m := (S m).zero_mem
  add_mem' hx hy m := (S m).add_mem (hx m) (hy m)
  smul_mem' r x hx := by
    classical
    have key {m n : M} (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) {g : 𝟙_ C ⟶ φ.obj ⟨n⟩} (hg : g ∈ S n) (k : M) :
        (of φ m f * of φ n g) k ∈ S k := by
      rw [of_mul_of' φ rfl]
      obtain rfl | hk := eq_or_ne (m + n) k
      · simpa using hS rfl f hg
      · simp [DirectSum.of_eq_of_ne _ _ _ hk.symm]
    intro k
    rw [smul_eq_mul, ← DirectSum.sum_support_of r, ← DirectSum.sum_support_of x,
      Finset.sum_mul_sum, DirectSum.sum_apply]
    refine sum_mem fun m _ ↦ ?_
    rw [DirectSum.sum_apply]
    exact sum_mem fun n _ ↦ key _ (hx n) k
  is_homogeneous' m x hx n := by
    rw [DirectSum.coe_decompose_summand]
    obtain rfl | hn := eq_or_ne m n
    · simpa using hx m
    · simp [DirectSum.of_eq_of_ne _ _ _ hn.symm]

variable {hS : ∀ ⦃m n k : M⦄ (h : m + n = k) (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) ⦃g : 𝟙_ C ⟶ φ.obj ⟨n⟩⦄,
  g ∈ S n → homMul φ h f g ∈ S k}

/-- An element lies in `TauCeti.GradedCentralRing.homogeneousIdeal` exactly when its components lie
in the given subgroups. -/
lemma mem_homogeneousIdeal_iff {x : GradedCentralRing φ} :
    x ∈ homogeneousIdeal S hS ↔ ∀ m, x m ∈ S m := Iff.rfl

/-- A morphism `𝟙_ C ⟶ φ m` lies in `TauCeti.GradedCentralRing.homogeneousIdeal` exactly when it
lies in the given subgroup. -/
@[simp]
lemma of_mem_homogeneousIdeal_iff {m : M} {f : 𝟙_ C ⟶ φ.obj ⟨m⟩} :
    of φ m f ∈ homogeneousIdeal S hS ↔ f ∈ S m := by
  rw [mem_homogeneousIdeal_iff]
  refine ⟨fun h ↦ by simpa using h m, fun h n ↦ ?_⟩
  obtain rfl | hn := eq_or_ne m n
  · simpa using h
  · simp [DirectSum.of_eq_of_ne _ _ _ hn.symm]

/-- A homogeneous ideal of the graded central ring is two-sided if right multiplication by
homogeneous elements preserves its homogeneous elements. -/
lemma isTwoSided_of_forall_homMul_mem {I : HomogeneousIdeal (grading φ)}
    (h : ∀ {m n : M} {f : 𝟙_ C ⟶ φ.obj ⟨m⟩} (g : 𝟙_ C ⟶ φ.obj ⟨n⟩),
      of φ m f ∈ I → of φ (m + n) (homMul φ rfl f g) ∈ I) : I.toIdeal.IsTwoSided where
  mul_mem_of_left {x} y hx := by
    classical
    rw [← DirectSum.sum_support_of x, ← DirectSum.sum_support_of y, Finset.sum_mul_sum]
    refine sum_mem fun m _ ↦ sum_mem fun n _ ↦ ?_
    rw [of_mul_of' φ rfl]
    exact h _ (DirectSum.coe_decompose_summand (R := ℤ) x m ▸ I.isHomogeneous m hx)

end HomogeneousIdeal

end Ring

section GradeZero

variable [AddMonoid M] [DecidableEq M] (φ : Discrete M ⥤ C) [φ.LaxMonoidal] [IsIso φ.discreteε]

/-- If the unit map `𝟙_ C ⟶ φ 0` is an isomorphism, for example if `φ` is a monoidal functor, the
degree-zero part of the graded central ring is the central ring `End (𝟙_ C)`. -/
noncomputable def gradeZeroRingEquiv : End (𝟙_ C) ≃+* grading φ 0 :=
  RingEquiv.ofBijective
    ((scalarRingHom φ).codRestrict (SetLike.GradeZero.subring (grading φ))
      fun r ↦ DirectSum.of_mem_summand (M := fun m : M ↦ (𝟙_ C ⟶ φ.obj ⟨m⟩)) 0
        (r.asHom ≫ φ.discreteε)) <| by
    refine ⟨RingHom.injective_codRestrict.2 fun r s h ↦ ?_, ?_⟩
    · rw [scalarRingHom_apply, scalarRingHom_apply] at h
      exact End.ext ((cancel_mono _).1 (DirectSum.of_injective
        (β := fun m : M ↦ (𝟙_ C ⟶ φ.obj ⟨m⟩)) _ h))
    · rintro ⟨x, hx⟩
      obtain ⟨f, rfl⟩ := DirectSum.mem_summand.1 hx
      exact ⟨.of (f ≫ inv φ.discreteε), Subtype.ext <|
        (scalarRingHom_apply φ _).trans (by simp)⟩

/-- The isomorphism with the degree-zero part is `TauCeti.GradedCentralRing.scalarRingHom`. -/
@[simp]
lemma coe_gradeZeroRingEquiv (r : End (𝟙_ C)) :
    (gradeZeroRingEquiv φ r : GradedCentralRing φ) = scalarRingHom φ r := (rfl)

/-- If the unit map `𝟙_ C ⟶ φ 0` is an isomorphism, the degree-zero part of the graded central ring
is commutative, like the central ring. -/
instance isMulCommutative_grading_zero : IsMulCommutative (grading φ 0) :=
  ⟨⟨fun x y ↦ by
    obtain ⟨r, rfl⟩ := (gradeZeroRingEquiv φ).surjective x
    obtain ⟨s, rfl⟩ := (gradeZeroRingEquiv φ).surjective y
    rw [← map_mul, mul_comm, map_mul]⟩⟩

/-- The scalar of a morphism `f : 𝟙_ C ⟶ φ 0`, as an element of degree zero, is `f` followed by the
inverse of the unit map. -/
@[simp]
lemma gradeZeroRingEquiv_symm_of (f : 𝟙_ C ⟶ φ.obj ⟨0⟩) (hf : of φ 0 f ∈ grading φ 0) :
    (gradeZeroRingEquiv φ).symm ⟨of φ 0 f, hf⟩ = .of (f ≫ inv φ.discreteε) := by
  rw [RingEquiv.symm_apply_eq]
  ext1
  simp [scalarRingHom_apply]

end GradeZero

section Map

variable {D : Type*} [Category* D] [Preadditive D] [MonoidalCategory D] [AddMonoid M]
  [DecidableEq M] (F : C ⥤ D) [F.LaxMonoidal] [F.Additive]
  (φ : Discrete M ⥤ C) [φ.LaxMonoidal]

/-- An additive lax monoidal functor `F` induces a graded ring homomorphism from the graded central
ring of `φ` to that of `φ ⋙ F`. It takes `f : 𝟙_ C ⟶ φ m` to `𝟙_ D ⟶ F (𝟙_ C) ⟶ F (φ m)`. -/
def map : GradedRingHom (grading φ) (grading (φ ⋙ F)) where
  __ := DirectSum.toSemiring
    (fun m ↦ (of (φ ⋙ F) m).comp <|
      AddMonoidHom.mk' (fun f ↦ Functor.LaxMonoidal.ε F ≫ F.map f) fun _ _ ↦ by simp)
    (by simp [one_def])
    (fun {m n} f g ↦ by
      simpa using (congrArg (of (φ ⋙ F) (m + n)) (homMul_map φ F rfl f g)).symm.trans
        (of_mul_of' (φ ⋙ F) rfl _ _).symm)
  map_mem hx := by
    obtain ⟨f, rfl⟩ := DirectSum.mem_summand.1 hx
    simp only [DirectSum.toSemiring_of]
    exact DirectSum.of_mem_summand (M := fun m : M ↦ (𝟙_ D ⟶ (φ ⋙ F).obj ⟨m⟩)) _ _

/-- The value of `TauCeti.GradedCentralRing.map` on a homogeneous element. -/
@[simp]
lemma map_of {m : M} (f : 𝟙_ C ⟶ φ.obj ⟨m⟩) :
    map F φ (of φ m f) = of (φ ⋙ F) m (Functor.LaxMonoidal.ε F ≫ F.map f) := by
  simp [map]

/-- The identity functor induces the identity of the graded central ring. -/
@[simp]
lemma map_id_apply (x : GradedCentralRing φ) : map (𝟭 C) φ x = x := by
  induction x using DirectSum.induction_on with
  | zero => exact map_zero _
  | of m f =>
    -- The family `φ ⋙ 𝟭 C` is `φ` by definition.
    exact (map_of (𝟭 C) φ f).trans (congrArg (of φ m) (by simp))
  | add x y hx hy => exact (map_add _ x y).trans (congrArg₂ _ hx hy)

/-- The map induced by a composite functor is the composite of the induced maps. -/
lemma map_comp_apply {E : Type*} [Category* E] [Preadditive E] [MonoidalCategory E] (G : D ⥤ E)
    [G.LaxMonoidal] [G.Additive] (x : GradedCentralRing φ) :
    map (F ⋙ G) φ x = map G (φ ⋙ F) (map F φ x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of m f =>
    rw [map_of, map_of, map_of]
    -- The families `φ ⋙ F ⋙ G` and `(φ ⋙ F) ⋙ G` are equal by definition.
    exact congrArg (of (φ ⋙ F ⋙ G) m) (by simp)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For a monoidal functor `F`, the map between graded central rings extends the ring homomorphism
`F.mapEndTensorUnit` between the central rings. -/
@[simp]
lemma map_scalarRingHom (F : C ⥤ D) [F.Monoidal] [F.Additive] (r : End (𝟙_ C)) :
    map F φ (scalarRingHom φ r) = scalarRingHom (φ ⋙ F) (F.mapEndTensorUnit r) := by
  simp [scalarRingHom_apply]

end Map

end GradedCentralRing

end TauCeti
