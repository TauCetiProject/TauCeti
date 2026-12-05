/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Internal.Module
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.AffineHom
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Module.Algebra

/-!
# The relative spectrum of a quasi-coherent algebra

Let `𝒜` be a monoid object of `Module F`, a quasi-coherent algebra over a presheaf `F` on the
algebraic affine site. Its *relative spectrum* `relativeSpec 𝒜` is the presheaf whose points with
values in an `R`-algebra `A` are pairs of a point `x ∈ F(A)` and an `A`-algebra map `𝒜_x → A`,
written as a morphism of monoid objects `monAt 𝒜 x ⟶ Mon.trivial (ModuleCat A)`. Along
`φ : A ⟶ B` such a pair is sent to `F(φ) x` and the `B`-algebra map
`𝒜_{F(φ) x} ≅ B ⊗_A 𝒜_x → B` extending `φ ∘ s`; this uses the monoidal adjunction between
extension and restriction of scalars, lifted to monoid objects (`Module.liftEquiv`).

When `𝒜` is commutative, the projection `relativeSpecProj 𝒜 : relativeSpec 𝒜 ⟶ F` is affine:
its pullback along a point `x ∈ F(A)` is represented by the `R`-algebra `𝒜_x`
(`RelativeSpec.algebraAt 𝒜 x`), since `R`-algebra maps `𝒜_x → B` are exactly the pairs of an
algebra map `φ : A ⟶ B` and an `A`-algebra map `𝒜_x → B` over `φ`.

## Main declarations

* `TauCeti.FunctorOfPoints.relativeSpec 𝒜`: the relative spectrum, a presheaf on the algebraic
  affine site.
* `TauCeti.FunctorOfPoints.relativeSpecProj 𝒜`: its projection to `F`.
* `TauCeti.FunctorOfPoints.isAffineHom_relativeSpecProj`: the projection is affine.

## References

* [Stacks Project, Section 01LQ](https://stacks.math.columbia.edu/tag/01LQ), for the relative
  spectrum in the locally ringed space setting.
-/

@[expose] public section

universe u

open CategoryTheory Opposite MonoidalCategory TensorProduct
open scoped ChangeOfRings

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R]

/-- The unitor `extendScalarsId'` sends `1 ⊗ m` to `m`. -/
lemma _root_.ModuleCat.extendScalarsId'_hom_app_one_tmul {A : Type u} [CommRing A]
    {f : A →+* A} (hf : f = RingHom.id A) (M : ModuleCat.{u} A) (m : M) :
    (ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _
      ((ModuleCat.extendScalarsId' hf).hom.app M) m = m := by
  subst hf
  rw [ModuleCat.extendScalarsId'_rfl]
  exact ModuleCat.extendScalarsId_hom_app_one_tmul M m

namespace Module

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (M : Module F)

/-- Base change along the identity sends `m` to `m`, up to the identification
`F(𝟙) x = x`. -/
lemma baseChangeSemilinearMap_id {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) (m : M.obj x) :
    M.baseChangeSemilinearMap (𝟙 A) x m =
      (eqToHom (by simp) : M.obj x ⟶ M.obj (F.map (𝟙 A).op.op x)).hom m := by
  rw [baseChangeSemilinearMap_apply, M.baseChange_id]
  exact congrArg (eqToHom _ : M.obj x ⟶ _).hom (ModuleCat.extendScalarsId'_hom_app_one_tmul _ _ m)

/-- Base change along a composite is the composite of base changes, up to the identification
`F(φ ≫ ψ) x = F(ψ) (F(φ) x)`. -/
lemma baseChangeSemilinearMap_comp {A B C : CommAlgCat.{u} R} (φ : A ⟶ B) (ψ : B ⟶ C)
    (x : F.obj (op (op A))) (m : M.obj x) :
    M.baseChangeSemilinearMap (φ ≫ ψ) x m =
      (eqToHom (by simp) : M.obj (F.map ψ.op.op (F.map φ.op.op x)) ⟶
        M.obj (F.map (φ ≫ ψ).op.op x)).hom
        (M.baseChangeSemilinearMap ψ _ (M.baseChangeSemilinearMap φ x m)) := by
  rw [baseChangeSemilinearMap_apply, M.baseChange_comp, baseChangeSemilinearMap_apply,
    baseChangeSemilinearMap_apply]
  refine congrArg (eqToHom _ : M.obj (F.map ψ.op.op (F.map φ.op.op x)) ⟶ _).hom
    (congrArg (M.baseChange ψ _).hom.hom ?_)
  erw [ModuleCat.extendScalarsComp'_hom_app_one_tmul]
  rfl

variable (𝒜 : Mon (Module F))

/-- The monoid object of `A`-modules `B`, an `A`-algebra through `φ : A ⟶ B`. -/
noncomputable abbrev restrictMon {A B : CommAlgCat.{u} R} (φ : A ⟶ B) : Mon (ModuleCat.{u} A) :=
  (ModuleCat.restrictScalars.{u} (φ.hom : A →+* B)).mapMon.obj (Mon.trivial (ModuleCat.{u} B))

/-- The structure map `A ⟶ B` of `restrictMon φ`, the unique monoid morphism from the unit. -/
noncomputable abbrev toRestrictMon {A B : CommAlgCat.{u} R} (φ : A ⟶ B) :
    Mon.trivial (ModuleCat.{u} A) ⟶ restrictMon φ :=
  default

lemma toRestrictMon_hom_apply {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (a : A) :
    (toRestrictMon φ).hom.hom a = φ a :=
  (congrArg (fun g ↦ g.hom a) (IsMonHom.one_hom (toRestrictMon φ).hom)).trans
    (ModuleCat.restrictScalars_η (φ.hom : A →+* B) a)

/-- Algebra maps `𝒜_x → B` over `φ : A ⟶ B` correspond to `B`-algebra maps `𝒜_{F(φ) x} → B`, by
base change. -/
noncomputable def liftEquiv {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (x : F.obj (op (op A))) :
    (monAt 𝒜 x ⟶ restrictMon φ) ≃ (monAt 𝒜 (F.map φ.op.op x) ⟶ Mon.trivial (ModuleCat.{u} B)) :=
  ((ModuleCat.extendRestrictScalarsAdj.{u} (φ.hom : A →+* B)).mapMon.homEquiv _ _).symm.trans
    ((baseChangeMonIso 𝒜 φ x).homCongr (Iso.refl _))

lemma liftEquiv_symm_apply {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (x : F.obj (op (op A)))
    (t : monAt 𝒜 (F.map φ.op.op x) ⟶ Mon.trivial (ModuleCat.{u} B)) (m : 𝒜.X.obj x) :
    ((liftEquiv 𝒜 φ x).symm t).hom.hom m = t.hom.hom (𝒜.X.baseChangeSemilinearMap φ x m) := by
  simp [liftEquiv, Adjunction.homEquiv_unit, baseChangeSemilinearMap_apply]
  rfl

/-- The `B`-algebra map `liftEquiv 𝒜 φ x f` is determined by its values on `1 ⊗ m`. -/
lemma eq_liftEquiv_iff {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (x : F.obj (op (op A)))
    (f : monAt 𝒜 x ⟶ restrictMon φ)
    (t : monAt 𝒜 (F.map φ.op.op x) ⟶ Mon.trivial (ModuleCat.{u} B)) :
    t = liftEquiv 𝒜 φ x f ↔
      ∀ m : 𝒜.X.obj x, t.hom.hom (𝒜.X.baseChangeSemilinearMap φ x m) = f.hom.hom m := by
  rw [← Equiv.symm_apply_eq]
  refine ⟨fun h m ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, liftEquiv_symm_apply]
  · ext m
    exact (liftEquiv_symm_apply 𝒜 φ x t m).trans (h m)

lemma liftEquiv_apply {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (x : F.obj (op (op A)))
    (f : monAt 𝒜 x ⟶ restrictMon φ) (m : 𝒜.X.obj x) :
    (liftEquiv 𝒜 φ x f).hom.hom (𝒜.X.baseChangeSemilinearMap φ x m) = f.hom.hom m :=
  (eq_liftEquiv_iff 𝒜 φ x f _).1 rfl m

end Module

namespace RelativeSpec

open _root_.TauCeti.FunctorOfPoints.Module

variable {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (𝒜 : Mon (Module F))

/-- The points of the relative spectrum of `𝒜` with values in `A`: a point `x ∈ F(A)` together
with an `A`-algebra map `𝒜_x → A`. -/
abbrev Pt (A : CommAlgCat.{u} R) : Type u :=
  (x : F.obj (op (op A))) × (monAt 𝒜 x ⟶ Mon.trivial (ModuleCat.{u} A))

variable {𝒜}

/-- Two points of the relative spectrum agree if their points of `F` agree and their algebra maps
agree up to the identification of the algebras. -/
lemma Pt.mk_eq_mk {A : CommAlgCat.{u} R} {x y : F.obj (op (op A))} (h : x = y)
    {s : monAt 𝒜 x ⟶ Mon.trivial (ModuleCat.{u} A)} {t : monAt 𝒜 y ⟶ Mon.trivial (ModuleCat.{u} A)}
    (h' : s = eqToHom (by rw [h]) ≫ t) : (⟨x, s⟩ : Pt 𝒜 A) = ⟨y, t⟩ := by
  subst h
  simpa using h'

/-- Transport of an algebra map along an equality of points. -/
lemma eqToHom_comp_apply {A : CommAlgCat.{u} R} {x y : F.obj (op (op A))} (h : x = y)
    {N : Mon (ModuleCat.{u} A)} (t : monAt 𝒜 y ⟶ N) (m : 𝒜.X.obj x) :
    ((eqToHom (by rw [h]) ≫ t : monAt 𝒜 x ⟶ N)).hom.hom m =
      t.hom.hom ((eqToHom (by rw [h]) : 𝒜.X.obj x ⟶ 𝒜.X.obj y).hom m) := by
  subst h
  rfl

omit [CommRing R] in
lemma eqToHom_hom_eqToHom_hom {A : Type u} [CommRing A] {M N P : ModuleCat.{u} A} (h : M = N)
    (h' : N = P) (m : M) : (eqToHom h').hom ((eqToHom h).hom m) = (eqToHom (h.trans h')).hom m := by
  subst h h'
  rfl

lemma comp_toRestrictMon_apply {A B : CommAlgCat.{u} R} (φ : A ⟶ B) {M : Mon (ModuleCat.{u} A)}
    (s : M ⟶ Mon.trivial (ModuleCat.{u} A)) (m : M.X) :
    (s ≫ toRestrictMon φ).hom.hom m = φ (s.hom.hom m) :=
  toRestrictMon_hom_apply φ _

variable (𝒜)

/-- The map of points of the relative spectrum along `φ : A ⟶ B`, by base change. -/
noncomputable def map {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (p : Pt 𝒜 A) : Pt 𝒜 B :=
  ⟨F.map φ.op.op p.1, liftEquiv 𝒜 φ p.1 (p.2 ≫ toRestrictMon φ)⟩

lemma map_id {A : CommAlgCat.{u} R} (p : Pt 𝒜 A) : map 𝒜 (𝟙 A) p = p := by
  obtain ⟨x, s⟩ := p
  refine Pt.mk_eq_mk (x := F.map (𝟙 A).op.op x) (by simp)
    ((eq_liftEquiv_iff 𝒜 (𝟙 A) x _ _).2 fun m ↦ ?_).symm
  erw [comp_toRestrictMon_apply, eqToHom_comp_apply (by simp), baseChangeSemilinearMap_id,
    eqToHom_hom_eqToHom_hom, eqToHom_refl]
  rfl

/-- The base change along `ψ` of the point given by an algebra map `s : 𝒜_x → B` over `φ` is the
point given by the algebra map `ψ ∘ s` over `χ = φ ≫ ψ`. -/
lemma map_mk {A B C : CommAlgCat.{u} R} (x : F.obj (op (op A))) {φ : A ⟶ B} {ψ : B ⟶ C}
    {χ : A ⟶ C} (hχ : φ ≫ ψ = χ) (s : monAt 𝒜 x ⟶ restrictMon φ)
    (s' : monAt 𝒜 x ⟶ restrictMon χ) (hs : ∀ m, s'.hom.hom m = ψ (s.hom.hom m)) :
    map 𝒜 ψ ⟨F.map φ.op.op x, liftEquiv 𝒜 φ x s⟩ = ⟨F.map χ.op.op x, liftEquiv 𝒜 χ x s'⟩ := by
  subst hχ
  refine (Pt.mk_eq_mk (x := F.map (φ ≫ ψ).op.op x) (by simp)
    ((eq_liftEquiv_iff 𝒜 (φ ≫ ψ) x _ _).2 fun m ↦ ?_).symm).symm
  erw [eqToHom_comp_apply (by simp), baseChangeSemilinearMap_comp, eqToHom_hom_eqToHom_hom,
    eqToHom_refl]
  erw [liftEquiv_apply, comp_toRestrictMon_apply, liftEquiv_apply]
  exact (hs m).symm

lemma map_comp {A B C : CommAlgCat.{u} R} (φ : A ⟶ B) (ψ : B ⟶ C) (p : Pt 𝒜 A) :
    map 𝒜 (φ ≫ ψ) p = map 𝒜 ψ (map 𝒜 φ p) :=
  (map_mk 𝒜 p.1 rfl _ _ fun m ↦ by
    rw [comp_toRestrictMon_apply, comp_toRestrictMon_apply]; rfl).symm

section Algebra

open MonObj

variable {A B : CommAlgCat.{u} R}

/-- The unit of `restrictMon φ` is `φ`. -/
lemma restrictMon_one_apply (φ : A ⟶ B) (a : A) : η[(restrictMon φ).X] a = φ a :=
  ModuleCat.restrictScalars_η (φ.hom : A →+* B) a

/-- The multiplication of `restrictMon φ` is that of `B`. -/
lemma restrictMon_mul_apply (φ : A ⟶ B) (b b' : B) :
    μ[(restrictMon φ).X] (b ⊗ₜ b') = @HMul.hMul B B B _ b b' := by
  erw [Functor.obj.μ_def, ModuleCat.comp_apply]
  exact (congrArg _ (ModuleCat.restrictScalars_μ_tmul (φ.hom : A →+* B) (𝟙_ (ModuleCat.{u} B))
    (𝟙_ (ModuleCat.{u} B)) b b')).trans
    ((ModuleCat.MonoidalCategory.leftUnitor_hom_apply (M := 𝟙_ (ModuleCat.{u} B)) b b').trans
      (smul_eq_mul _ _))

/-- A monoid morphism `M ⟶ restrictMon φ` sends the unit `η a` to `φ a`. -/
lemma hom_one_apply {M : Mon (ModuleCat.{u} A)} (φ : A ⟶ B) (s : M ⟶ restrictMon φ) (a : A) :
    s.hom.hom (η[M.X] a) = φ a :=
  (congrArg (fun g ↦ g.hom a) (IsMonHom.one_hom s.hom)).trans (restrictMon_one_apply φ a)

/-- A monoid morphism `M ⟶ restrictMon φ` is multiplicative. -/
lemma hom_mul_apply {M : Mon (ModuleCat.{u} A)} (φ : A ⟶ B) (s : M ⟶ restrictMon φ)
    (a b : M.X) :
    s.hom.hom (μ[M.X] (a ⊗ₜ b)) = @HMul.hMul B B B _ (s.hom.hom a) (s.hom.hom b) :=
  (congrArg (fun g ↦ g.hom (a ⊗ₜ b)) (IsMonHom.mul_hom s.hom)).trans
    (restrictMon_mul_apply φ _ _)

variable [IsCommMonObj 𝒜.X] (x : F.obj (op (op A)))

/-- The multiplication of `𝒜_x` is commutative. -/
lemma mul_comm_apply (a b : (monAt 𝒜 x).X) :
    μ[(monAt 𝒜 x).X] (a ⊗ₜ b) = μ[(monAt 𝒜 x).X] (b ⊗ₜ a) :=
  congrArg (fun g ↦ (Hom.app g x).hom (b ⊗ₜ a)) (IsCommMonObj.mul_comm 𝒜.X)

/-- The commutative `A`-algebra `𝒜_x`, as a type. -/
def AlgebraAt : Type u := (monAt 𝒜 x).X

noncomputable instance : CommRing (AlgebraAt 𝒜 x) :=
  { (ModuleCat.MonModuleEquivalenceAlgebra.MonObj.toRing (monAt 𝒜 x).X :
      Ring (monAt 𝒜 x).X) with
    mul_comm := mul_comm_apply 𝒜 x }

noncomputable instance : Algebra A (AlgebraAt 𝒜 x) :=
  ModuleCat.MonModuleEquivalenceAlgebra.Algebra_of_Mon_ (monAt 𝒜 x).X

noncomputable instance : Algebra R (AlgebraAt 𝒜 x) :=
  Algebra.compHom _ (algebraMap R A)

instance : IsScalarTower R A (AlgebraAt 𝒜 x) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The commutative `R`-algebra `𝒜_x`. -/
noncomputable abbrev algebraAt : CommAlgCat.{u} R :=
  CommAlgCat.of R (AlgebraAt 𝒜 x)

/-- The structure map `A ⟶ 𝒜_x`. -/
noncomputable abbrev algebraAtι : A ⟶ algebraAt 𝒜 x :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom R A (AlgebraAt 𝒜 x))

variable {𝒜 x}

/-- An algebra map `𝒜_x → B` from a monoid morphism `𝒜_x ⟶ restrictMon φ`. -/
noncomputable def toAlgHom (φ : A ⟶ B) (s : monAt 𝒜 x ⟶ restrictMon φ) : algebraAt 𝒜 x ⟶ B :=
  CommAlgCat.ofHom
    { toFun c := s.hom.hom c
      map_one' := (hom_one_apply φ s 1).trans φ.hom.map_one
      map_mul' a b := hom_mul_apply φ s a b
      map_zero' := s.hom.hom.map_zero
      map_add' := s.hom.hom.map_add
      commutes' r := (hom_one_apply φ s _).trans (φ.hom.commutes r) }

/-- The monoid morphism `𝒜_x ⟶ restrictMon (ι ≫ h)` underlying an algebra map `h : 𝒜_x → B`. -/
noncomputable def ofAlgHom (h : algebraAt 𝒜 x ⟶ B) :
    monAt 𝒜 x ⟶ restrictMon (algebraAtι 𝒜 x ≫ h) where
  hom := ModuleCat.ofHom (X := (monAt 𝒜 x).X) (Y := (restrictMon (algebraAtι 𝒜 x ≫ h)).X)
    { toFun c := h.hom c
      map_add' := h.hom.map_add
      map_smul' a c := (congrArg h.hom (Algebra.smul_def (A := AlgebraAt 𝒜 x) a c)).trans
        (h.hom.map_mul _ _) }
  isMonHom_hom :=
    { one_hom := by
        ext
        exact (restrictMon_one_apply (algebraAtι 𝒜 x ≫ h) 1).symm
      mul_hom := by
        refine ModuleCat.MonoidalCategory.tensor_ext fun a b ↦ ?_
        exact (h.hom.map_mul a b).trans (restrictMon_mul_apply _ _ _).symm }

lemma algebraAtι_comp_toAlgHom (φ : A ⟶ B) (s : monAt 𝒜 x ⟶ restrictMon φ) :
    algebraAtι 𝒜 x ≫ toAlgHom φ s = φ := by
  ext a
  exact hom_one_apply φ s a

variable (𝒜 x) in
/-- The point of the relative spectrum with values in `B` given by an algebra map `𝒜_x → B`. -/
noncomputable def ptOfAlgHom (h : algebraAt 𝒜 x ⟶ B) : Pt 𝒜 B :=
  ⟨F.map (algebraAtι 𝒜 x ≫ h).op.op x, liftEquiv 𝒜 _ x (ofAlgHom h)⟩

lemma map_ptOfAlgHom {C : CommAlgCat.{u} R} (h : algebraAt 𝒜 x ⟶ B) (k : B ⟶ C) :
    map 𝒜 k (ptOfAlgHom 𝒜 x h) = ptOfAlgHom 𝒜 x (h ≫ k) :=
  map_mk 𝒜 x (Category.assoc _ _ _) _ _ fun _ ↦ rfl

end Algebra

/-- Points given by algebra maps over equal morphisms with equal underlying functions agree. -/
lemma mk_liftEquiv_congr {A B : CommAlgCat.{u} R} (x : F.obj (op (op A))) {φ φ' : A ⟶ B}
    (hφ : φ = φ') {s : monAt 𝒜 x ⟶ restrictMon φ} {s' : monAt 𝒜 x ⟶ restrictMon φ'}
    (hs : ∀ m, s.hom.hom m = s'.hom.hom m) :
    (⟨F.map φ.op.op x, liftEquiv 𝒜 φ x s⟩ : Pt 𝒜 B) = ⟨F.map φ'.op.op x, liftEquiv 𝒜 φ' x s'⟩ := by
  subst hφ
  obtain rfl : s = s' := by
    ext m
    exact hs m
  rfl

/-- Equal points given by algebra maps over equal morphisms have equal underlying functions. -/
lemma hom_apply_eq_of_mk_liftEquiv_eq {A B : CommAlgCat.{u} R} (x : F.obj (op (op A)))
    {φ φ' : A ⟶ B} (hφ : φ = φ') {s : monAt 𝒜 x ⟶ restrictMon φ}
    {s' : monAt 𝒜 x ⟶ restrictMon φ'}
    (h : (⟨F.map φ.op.op x, liftEquiv 𝒜 φ x s⟩ : Pt 𝒜 B) =
      ⟨F.map φ'.op.op x, liftEquiv 𝒜 φ' x s'⟩) (m : 𝒜.X.obj x) :
    s.hom.hom m = s'.hom.hom m := by
  subst hφ
  obtain rfl := (liftEquiv 𝒜 φ x).injective (eq_of_heq (Sigma.mk.inj h).2)
  rfl

end RelativeSpec

open RelativeSpec in
/-- The relative spectrum of a monoid `𝒜` in modules over `F`: its points with values in `A` are
the points `x ∈ F(A)` together with an `A`-algebra map `𝒜_x → A`, functorial by base change. -/
@[simps]
noncomputable def relativeSpec {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (𝒜 : Mon (Module F)) :
    (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u where
  obj A := Pt 𝒜 A.unop.unop
  map f := ↾(map 𝒜 f.unop.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ (RelativeSpec.map_id 𝒜)
  map_comp f g := ConcreteCategory.hom_ext _ _ (RelativeSpec.map_comp 𝒜 f.unop.unop g.unop.unop)

/-- The projection of the relative spectrum of `𝒜` to `F`. -/
@[simps]
noncomputable def relativeSpecProj {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    (𝒜 : Mon (Module F)) : relativeSpec 𝒜 ⟶ F where
  app A := ↾Sigma.fst

open RelativeSpec in
/-- The projection of the relative spectrum of a commutative monoid `𝒜` in modules over `F` is an
affine morphism: its pullback along a point `x ∈ F(A)` is represented by the algebra `𝒜_x`. -/
theorem isAffineHom_relativeSpecProj {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u}
    (𝒜 : Mon (Module F)) [IsCommMonObj 𝒜.X] : IsAffineHom (relativeSpecProj 𝒜) := by
  rintro ⟨A⟩ g
  obtain ⟨x, rfl⟩ := yonedaEquiv.symm.surjective g
  refine ⟨op (algebraAt 𝒜 x), (algebraAtι 𝒜 x).op,
    { app B := ↾fun h ↦ ptOfAlgHom 𝒜 x (Quiver.Hom.unop h : algebraAt 𝒜 x ⟶ B.unop.unop)
      naturality _ _ k := ConcreteCategory.hom_ext _ _ fun h ↦
        (map_ptOfAlgHom h.unop k.unop.unop).symm },
    IsPullback.of_forall_isPullback_app fun ⟨⟨B⟩⟩ ↦ ?_⟩
  refine (Limits.Types.isPullback_iff _ _ _ _).2 ⟨rfl, fun h h' ⟨ht, hl⟩ ↦ ?_, fun p k hk ↦ ?_⟩
  · have hl' : algebraAtι 𝒜 x ≫ h.unop = algebraAtι 𝒜 x ≫ h'.unop := congrArg Quiver.Hom.unop hl
    refine Quiver.Hom.unop_inj (CommAlgCat.hom_ext (AlgHom.ext fun c ↦ ?_))
    exact hom_apply_eq_of_mk_liftEquiv_eq 𝒜 x hl' (s := ofAlgHom h.unop) (s' := ofAlgHom h'.unop)
      ht c
  · obtain ⟨y, t⟩ := p
    have hk' : F.map k.unop.op.op x = y := hk.symm
    let s := (Module.liftEquiv 𝒜 k.unop x).symm (eqToHom (by rw [hk']) ≫ t)
    refine ⟨(toAlgHom k.unop s).op, ?_, Quiver.Hom.unop_inj (algebraAtι_comp_toAlgHom _ s)⟩
    exact (mk_liftEquiv_congr 𝒜 x (algebraAtι_comp_toAlgHom _ s) fun _ ↦ rfl).trans
      (Pt.mk_eq_mk hk' ((Module.liftEquiv 𝒜 k.unop x).apply_symm_apply _))

end TauCeti.FunctorOfPoints
