/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.TensorPoints
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Points
public import TauCeti.GroupTheory.GroupExtension.Gauge

/-!
# Regular factor sets of vector extensions

For an extension of affine groups with vector kernel and a regular section, its factor
set is a regular two-cochain. The group-extension cocycle identity identifies this cochain
as closed for the given linear quotient action. A regular primitive corrects the section
to a group-scheme section, by multiplication on the left with the negative primitive.
A morphism of extensions that carries one regular section to another preserves their
factor sets.

Any two regular sections `s` and `t` differ by a regular one-cochain `a` with values in the
kernel, `t(g) = a(g) s(g)`, and every regular one-cochain translates a regular section into a
regular section. When the quotient acts on the kernel through the given comodule structure, the
factor set of `t` is the factor set of `s` plus the coboundary of `a`. So the factor sets of the
regular sections form exactly one cohomology class
(`TauCeti.CommHopfAlgCat.IsShortExact.exists_vectorFactorSet_eq_iff`), and the factor set of a
section that is a morphism of group schemes vanishes.

The vector kernel is presented as `Spec (Sym P)`, for a finite projective module `P`.
Its coefficient module is `P*`, and all calculations take place on points over arbitrary
commutative algebras. No diagonalizability hypothesis is needed for this calculation;
such a hypothesis can supply a primitive by averaging in applications.

The factor-set and gauge calculations reuse `TauCeti.GroupExtension.factorSetFun` and
`TauCeti.GroupExtension.isMulCocycle₂_factorSetFun`, and
`GroupExtension.Section.factorSetFun_gauge` gives the correction law.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§15.9–15.10 and Proposition 15.31.
* G. McNinch, *Levi decompositions of a linear algebraic group*, Transform. Groups 15 (2010),
  §4.4.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct TauCeti.Comodule

namespace TauCeti.CommHopfAlgCat.IsShortExact

universe u

variable {R : Type u} [CommRing R] {D E : _root_.CommHopfAlgCat.{u} R}
  {P : Type u} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
  {p : D ⟶ E} {i : E ⟶ _root_.CommHopfAlgCat.of R (SymmetricAlgebra R P)}
  (h : IsShortExact p i) (s : E →ₐ[R] D)
  (hs : s.comp p.hom.toAlgHom = AlgHom.id R D)

/-- An affine vector extension with a regular section gives an extension of point groups
whose kernel is in tensor coordinates. -/
noncomputable def vectorPointsExtension (A : CommAlgCat.{u} R) :
    GroupExtension (Multiplicative (A ⊗[R] Module.Dual R P))
      (WithConv (E →ₐ[R] A)) (WithConv (D →ₐ[R] A)) where
  inl := (BialgHom.mapDomain i.hom).comp (AdditiveGroup.tensorPointsMulEquiv P A).toMonoidHom
  rightHom := BialgHom.mapDomain p.hom
  inl_injective := (BialgHom.mapDomain_injective_of_surjective i.hom h.surjective).comp
    (AdditiveGroup.tensorPointsMulEquiv P A).injective
  range_inl_eq_ker_rightHom := by
    rw [MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr (AdditiveGroup.tensorPointsMulEquiv P A).surjective,
      Subgroup.map_top]
    exact (h.ker_mapPointsFunctor_app_eq_range A).symm
  rightHom_surjective g := by
    refine ⟨toConv (g.ofConv.comp s), ?_⟩
    apply WithConv.ofConv_injective
    simp only [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_assoc, hs, AlgHom.comp_id]

/-- The given regular section as a section of the extension of point groups. -/
noncomputable def vectorPointsSection (A : CommAlgCat.{u} R) :
    (h.vectorPointsExtension s hs A).Section where
  toFun g := toConv (g.ofConv.comp s)
  rightInverse_rightHom g := by
    apply WithConv.ofConv_injective
    simp [vectorPointsExtension, AlgHom.comp_assoc, hs]

@[simp]
theorem vectorPointsSection_apply (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)) :
    h.vectorPointsSection s hs A g = toConv (g.ofConv.comp s) := (rfl)

/-- The kernel inclusion in tensor coordinates is the original closed inclusion composed
with the vector-group points equivalence. -/
@[simp]
theorem vectorPointsExtension_inl (A : CommAlgCat.{u} R)
    (x : Multiplicative (A ⊗[R] Module.Dual R P)) :
    (h.vectorPointsExtension s hs A).inl x =
      BialgHom.mapDomain i.hom (AdditiveGroup.tensorPointsMulEquiv P A x) := (rfl)

/-- The projection of the extension of points is induced by the original quotient. -/
@[simp]
theorem vectorPointsExtension_rightHom (A : CommAlgCat.{u} R) :
    (h.vectorPointsExtension s hs A).rightHom = BialgHom.mapDomain p.hom := (rfl)

/-- The point section of a regular section is a section of the projection of points. -/
theorem mapDomain_vectorPointsSection (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)) :
    BialgHom.mapDomain p.hom (h.vectorPointsSection s hs A g) = g :=
  (h.vectorPointsSection s hs A).rightHom_section g

/-- Tensor coordinates for the kernel inclusion are natural in the value algebra. -/
theorem mapValue_vectorPointsExtension_inl {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (x : A ⊗[R] Module.Dual R P) :
    AlgHom.mapValue φ.hom ((h.vectorPointsExtension s hs A).inl (Multiplicative.ofAdd x)) =
      (h.vectorPointsExtension s hs B).inl
        (Multiplicative.ofAdd (LinearMap.rTensor (Module.Dual R P) φ.hom.toLinearMap x)) := by
  simp only [vectorPointsExtension_inl]
  rw [← MonoidHom.comp_apply, ← BialgHom.mapValue_mapDomain,
    MonoidHom.comp_apply, AdditiveGroup.mapValue_tensorPointsMulEquiv]

/-- The point sections induced by a scheme section are natural in the value algebra. -/
theorem mapValue_vectorPointsSection {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (g : WithConv (D →ₐ[R] A)) :
    AlgHom.mapValue φ.hom (h.vectorPointsSection s hs A g) =
      h.vectorPointsSection s hs B (AlgHom.mapValue φ.hom g) := by
  simp [AlgHom.comp_assoc]

/-- The factor set of a regular section is natural in the value algebra, in tensor
coordinates on the kernel. -/
theorem rTensor_vectorPointsSection_factorSet {A B : CommAlgCat.{u} R} (φ : A ⟶ B)
    (g j : WithConv (D →ₐ[R] A)) :
    LinearMap.rTensor (Module.Dual R P) φ.hom.toLinearMap
        (GroupExtension.factorSetFun (h.vectorPointsSection s hs A) (g, j)).toAdd =
      (GroupExtension.factorSetFun (h.vectorPointsSection s hs B)
        (AlgHom.mapValue φ.hom g, AlgHom.mapValue φ.hom j)).toAdd := by
  apply Multiplicative.ofAdd.injective
  apply (h.vectorPointsExtension s hs B).inl_injective
  rw [← mapValue_vectorPointsExtension_inl, ofAdd_toAdd, ofAdd_toAdd]
  exact (h.vectorPointsSection s hs A).map_inl_factorSetFun (h.vectorPointsSection s hs B)
    (AlgHom.mapValue φ.hom) (AlgHom.mapValue φ.hom) (h.mapValue_vectorPointsSection s hs φ) g j

/-- The regular two-cochain of the factor set of a section, read off at the universal pair.
The convention is `s(g)s(j) = i(c(g,j))s(gj)`. -/
noncomputable def vectorFactorSet :
    (Module.Dual R P ⊗[R] D) ⊗[R] D :=
  (TensorProduct.assoc R (Module.Dual R P) D D).symm
    (TensorProduct.comm R (D ⊗[R] D) (Module.Dual R P)
      (GroupExtension.factorSetFun
        (h.vectorPointsSection s hs (CommAlgCat.of R (D ⊗[R] D)))
        (toConv (Algebra.TensorProduct.includeLeft (S := R)),
          toConv Algebra.TensorProduct.includeRight)).toAdd)

/-- Evaluation of the regular factor set agrees with the group-extension factor set on
every pair of algebra-valued points. -/
@[simp]
theorem pointTwoCochain_vectorFactorSet (A : CommAlgCat.{u} R)
    (g j : WithConv (D →ₐ[R] A)) :
    Comodule.pointTwoCochain (Module.Dual R P) g.ofConv j.ofConv (h.vectorFactorSet s hs) =
      (GroupExtension.factorSetFun (h.vectorPointsSection s hs A) (g, j)).toAdd := by
  rw [vectorFactorSet, Comodule.pointTwoCochain_assoc_symm_comm]
  have hn := h.rTensor_vectorPointsSection_factorSet s hs
    (CommAlgCat.ofHom (Algebra.TensorProduct.lift g.ofConv j.ofConv
      (fun _ _ ↦ Commute.all _ _)) : CommAlgCat.of R (D ⊗[R] D) ⟶ A)
    (toConv (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := D) (B := D)))
    (toConv (Algebra.TensorProduct.includeRight (R := R) (A := D) (B := D)))
  simpa using hn

/-- A section preserving the scheme identity preserves the identity on every point group. -/
theorem vectorPointsSection_one
    (hunit : (Bialgebra.counitAlgHom R D).comp s = Bialgebra.counitAlgHom R E)
    (A : CommAlgCat.{u} R) : h.vectorPointsSection s hs A 1 = 1 := by
  apply WithConv.ofConv_injective
  simp only [vectorPointsSection_apply, ofConv_toConv, AlgHom.convOne_def,
    AlgHom.comp_assoc, hunit]

/-- A normalized section has factor zero when the first argument is the identity. -/
theorem pointTwoCochain_vectorFactorSet_one_left
    (hunit : (Bialgebra.counitAlgHom R D).comp s = Bialgebra.counitAlgHom R E)
    (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)) :
    Comodule.pointTwoCochain (Module.Dual R P) (1 : WithConv (D →ₐ[R] A)).ofConv g.ofConv
      (h.vectorFactorSet s hs) = 0 := by
  rw [h.pointTwoCochain_vectorFactorSet s hs A 1 g,
    GroupExtension.Section.factorSetFun_one_left _ (h.vectorPointsSection_one s hs hunit A)]
  rfl

/-- A normalized section has factor zero when the second argument is the identity. -/
theorem pointTwoCochain_vectorFactorSet_one_right
    (hunit : (Bialgebra.counitAlgHom R D).comp s = Bialgebra.counitAlgHom R E)
    (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)) :
    Comodule.pointTwoCochain (Module.Dual R P) g.ofConv (1 : WithConv (D →ₐ[R] A)).ofConv
      (h.vectorFactorSet s hs) = 0 := by
  rw [h.pointTwoCochain_vectorFactorSet s hs A g 1,
    GroupExtension.Section.factorSetFun_one_right _ (h.vectorPointsSection_one s hs hunit A)]
  rfl

section Hom

variable {E' : _root_.CommHopfAlgCat.{u} R} {p' : D ⟶ E'}
  {i' : E' ⟶ _root_.CommHopfAlgCat.of R (SymmetricAlgebra R P)} (h' : IsShortExact p' i')
  (φ : E ⟶ E')

/-- A morphism `φ` of vector extensions that commutes with the kernel inclusions carries, on
points, the kernel inclusion of the second extension to that of the first. -/
theorem mapDomain_vectorPointsExtension_inl_of_comp_eq (hi : φ ≫ i' = i) (s' : E' →ₐ[R] D)
    (hs' : s'.comp p'.hom.toAlgHom = AlgHom.id R D) (A : CommAlgCat.{u} R)
    (x : Multiplicative (A ⊗[R] Module.Dual R P)) :
    BialgHom.mapDomain φ.hom ((h'.vectorPointsExtension s' hs' A).inl x) =
      (h.vectorPointsExtension s hs A).inl x := by
  subst hi
  rw [vectorPointsExtension_inl, vectorPointsExtension_inl, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- A morphism `φ` of vector extensions that carries a regular section `s'` of the second
extension to the regular section `s` of the first carries, on points, the point section of `s'`
to that of `s`. -/
theorem mapDomain_vectorPointsSection_of_comp_eq (s' : E' →ₐ[R] D)
    (hs' : s'.comp p'.hom.toAlgHom = AlgHom.id R D) (hss : s'.comp φ.hom.toAlgHom = s)
    (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)) :
    BialgHom.mapDomain φ.hom (h'.vectorPointsSection s' hs' A g) =
      h.vectorPointsSection s hs A g := by
  subst hss
  rw [vectorPointsSection_apply, vectorPointsSection_apply, BialgHom.mapDomain_apply,
    ofConv_toConv, AlgHom.comp_assoc]

/-- **A morphism of vector extensions that carries one regular section to another preserves
their factor sets.** Let `φ` be a morphism between two extensions of the same affine group by the
same vector group that commutes with the kernel inclusions. If it carries a regular section `s'`
of the second extension to the regular section `s` of the first, then the two sections have the
same factor set. -/
theorem vectorFactorSet_eq_of_hom_of_section_comp_eq (hi : φ ≫ i' = i) (s' : E' →ₐ[R] D)
    (hs' : s'.comp p'.hom.toAlgHom = AlgHom.id R D) (hss : s'.comp φ.hom.toAlgHom = s) :
    h.vectorFactorSet s hs = h'.vectorFactorSet s' hs' := by
  let B := CommAlgCat.of R (D ⊗[R] D)
  apply Comodule.pointTwoCochain_include_injective (Module.Dual R P)
  rw [h.pointTwoCochain_vectorFactorSet s hs B, h'.pointTwoCochain_vectorFactorSet s' hs' B]
  -- On points, `φ` carries the kernel inclusion and the section of the second extension to those
  -- of the first, hence the factor set of `s'` to that of `s`.
  have key := (h'.vectorPointsSection s' hs' B).map_inl_factorSetFun
    (h.vectorPointsSection s hs B) (BialgHom.mapDomain φ.hom) (MonoidHom.id _)
    (h.mapDomain_vectorPointsSection_of_comp_eq s hs h' φ s' hs' hss B)
    (toConv (Algebra.TensorProduct.includeLeft (S := R)))
    (toConv Algebra.TensorProduct.includeRight)
  rw [MonoidHom.id_apply, MonoidHom.id_apply,
    h.mapDomain_vectorPointsExtension_inl_of_comp_eq s hs h' φ hi s' hs'] at key
  exact congrArg Multiplicative.toAdd ((h.vectorPointsExtension s hs B).inl_injective key.symm)

end Hom

section LinearAction

variable [Comodule R D (Module.Dual R P)]
  (hact : ∀ (A : CommAlgCat.{u} R) (e : WithConv (E →ₐ[R] A))
    (x : A ⊗[R] Module.Dual R P),
    (h.vectorPointsExtension s hs A).conjAct e (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd
        (Comodule.endOfPoint (Module.Dual R P)
          ((h.vectorPointsExtension s hs A).rightHom e).ofConv x))

include hact

/-- Associativity makes the regular factor set a closed algebraic two-cochain for the
specified linear quotient action. -/
theorem hochschildDifferential_vectorFactorSet :
    Comodule.hochschildDifferential R D (Module.Dual R P) 2 (h.vectorFactorSet s hs) = 0 := by
  apply (Comodule.hochschildDifferential_two_eq_zero_iff (Module.Dual R P) _).mpr
  intro A _ _ g j k
  have ha : (h.vectorPointsExtension s hs (CommAlgCat.of R A)).InducesAction := by
    apply GroupExtension.inducesAction_iff.mpr
    intro e x
    rw [WithConv.points_smul_def]
    simpa only [ofAdd_toAdd] using hact (CommAlgCat.of R A) e x.toAdd
  have hc := GroupExtension.isMulCocycle₂_factorSetFun
    (h.vectorPointsSection s hs (CommAlgCat.of R A)) ha g j k
  have hadd := congrArg Multiplicative.toAdd hc
  simp only [toAdd_mul] at hadd
  simp only [h.pointTwoCochain_vectorFactorSet s hs (CommAlgCat.of R A)]
  simp only [WithConv.points_smul_def, toAdd_ofAdd] at hadd
  linear_combination (norm := module) -hadd

/-- Changing a regular section by a regular one-cochain changes its factor set by `db`.
The gauge multiplies on the left, fixing the sign of the subsequent correction. -/
theorem factorSetFun_gauge_pointCochain (b : Module.Dual R P ⊗[R] D)
    (A : CommAlgCat.{u} R) (g j : WithConv (D →ₐ[R] A)) :
    (GroupExtension.factorSetFun
      ((h.vectorPointsSection s hs A).gauge
        (fun g ↦ Multiplicative.ofAdd (Comodule.pointCochain (Module.Dual R P) g.ofConv b)))
      (g, j)).toAdd =
        Comodule.pointTwoCochain (Module.Dual R P) g.ofConv j.ofConv
          (h.vectorFactorSet s hs + Comodule.hochschildDifferential R D (Module.Dual R P) 1 b) := by
  rw [GroupExtension.Section.factorSetFun_gauge]
  simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, map_add,
    Comodule.pointTwoCochain_hochschildDifferential_one (Module.Dual R P) g j,
    pointTwoCochain_vectorFactorSet]
  rw [hact, (h.vectorPointsSection s hs A).rightHom_section g]
  simp only [toAdd_ofAdd]
  abel

/-- A regular primitive of the factor set corrects the section to a splitting on points. -/
noncomputable def correctedVectorPointsSplitting (b : Module.Dual R P ⊗[R] D)
    (hb : Comodule.hochschildDifferential R D (Module.Dual R P) 1 b = h.vectorFactorSet s hs)
    (A : CommAlgCat.{u} R) : (h.vectorPointsExtension s hs A).Splitting :=
  GroupExtension.Section.splittingOfFactorSetEqOne
    ((h.vectorPointsSection s hs A).gauge
      (fun g ↦ Multiplicative.ofAdd (Comodule.pointCochain (Module.Dual R P) g.ofConv (-b))))
      fun g j ↦ by
        apply Multiplicative.toAdd.injective
        rw [h.factorSetFun_gauge_pointCochain s hs hact]
        simp [hb]

/-- The corrected splitting multiplies the original section on the left by the kernel
point of the negative value of the primitive. -/
@[simp]
theorem correctedVectorPointsSplitting_apply (b : Module.Dual R P ⊗[R] D)
    (hb : Comodule.hochschildDifferential R D (Module.Dual R P) 1 b = h.vectorFactorSet s hs)
    (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)) :
    h.correctedVectorPointsSplitting s hs hact b hb A g =
      (h.vectorPointsExtension s hs A).inl
        (Multiplicative.ofAdd (-Comodule.pointCochain (Module.Dual R P) g.ofConv b)) *
          h.vectorPointsSection s hs A g := by
  rw [correctedVectorPointsSplitting, GroupExtension.Section.splittingOfFactorSetEqOne_apply,
    GroupExtension.Section.gauge_apply,
    map_neg (Comodule.pointCochain (Module.Dual R P) g.ofConv) b]

/-- The corrected splitting is natural in the value algebra. -/
theorem mapValue_correctedVectorPointsSplitting (b : Module.Dual R P ⊗[R] D)
    (hb : Comodule.hochschildDifferential R D (Module.Dual R P) 1 b = h.vectorFactorSet s hs)
    {A B : CommAlgCat.{u} R} (φ : A ⟶ B) (g : WithConv (D →ₐ[R] A)) :
    AlgHom.mapValue φ.hom (h.correctedVectorPointsSplitting s hs hact b hb A g) =
      h.correctedVectorPointsSplitting s hs hact b hb B (AlgHom.mapValue φ.hom g) := by
  simp only [correctedVectorPointsSplitting_apply, map_mul,
    h.mapValue_vectorPointsExtension_inl s hs φ, map_neg, Comodule.rTensor_pointCochain,
    h.mapValue_vectorPointsSection s hs φ]
  simp only [AlgHom.mapValue_apply, ofConv_toConv]

/-- The corrected splittings form a natural homomorphism of group-valued point functors. -/
noncomputable def correctedVectorPointsMap (b : Module.Dual R P ⊗[R] D)
    (hb : Comodule.hochschildDifferential R D (Module.Dual R P) 1 b = h.vectorFactorSet s hs) :
    HopfAlgebra.pointsFunctor (R := R) (H := D) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := E) where
  app A := GrpCat.ofHom (h.correctedVectorPointsSplitting s hs hact b hb A).toMonoidHom
  naturality {A B} φ := by
    ext g
    exact (h.mapValue_correctedVectorPointsSplitting s hs hact b hb φ g).symm

/-- The corrected natural transformation acts by the corrected point-group splitting. -/
@[simp]
theorem correctedVectorPointsMap_app_apply (b : Module.Dual R P ⊗[R] D)
    (hb : Comodule.hochschildDifferential R D (Module.Dual R P) 1 b = h.vectorFactorSet s hs)
    (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)) :
    (h.correctedVectorPointsMap s hs hact b hb).app A g =
      h.correctedVectorPointsSplitting s hs hact b hb A g := (rfl)

/-- The group-scheme section obtained from the corrected points by full faithfulness,
expressed contravariantly as a coordinate Hopf-algebra morphism. -/
noncomputable def correctedVectorSection (b : Module.Dual R P ⊗[R] D)
    (hb : Comodule.hochschildDifferential R D (Module.Dual R P) 1 b = h.vectorFactorSet s hs) :
    E ⟶ D :=
  homOfPointsMap (h.correctedVectorPointsMap s hs hact b hb)

/-- The group-scheme section induces the corrected splitting on every value algebra. -/
theorem mapPointsFunctor_correctedVectorSection (b : Module.Dual R P ⊗[R] D)
    (hb : Comodule.hochschildDifferential R D (Module.Dual R P) 1 b = h.vectorFactorSet s hs) :
    _root_.CommHopfAlgCat.Hom.mapPointsFunctor (h.correctedVectorSection s hs hact b hb) =
      h.correctedVectorPointsMap s hs hact b hb :=
  mapPointsFunctor_homOfPointsMap _

/-- The corrected group-scheme morphism is a section of the quotient morphism. -/
@[reassoc (attr := simp)]
theorem comp_correctedVectorSection (b : Module.Dual R P ⊗[R] D)
    (hb : Comodule.hochschildDifferential R D (Module.Dual R P) 1 b = h.vectorFactorSet s hs) :
    p ≫ h.correctedVectorSection s hs hact b hb = 𝟙 D := by
  apply Quiver.Hom.op_inj
  apply (pointsFunctor (R := R)).map_injective
  have heq :
      _root_.CommHopfAlgCat.Hom.mapPointsFunctor (p ≫ h.correctedVectorSection s hs hact b hb) =
        _root_.CommHopfAlgCat.Hom.mapPointsFunctor (𝟙 D) := by
    rw [_root_.CommHopfAlgCat.Hom.mapPointsFunctor_comp,
      h.mapPointsFunctor_correctedVectorSection s hs hact b hb,
      _root_.CommHopfAlgCat.Hom.mapPointsFunctor_id]
    ext A g
    exact (h.correctedVectorPointsSplitting s hs hact b hb A).rightHom_splitting g
  exact heq

end LinearAction

/-! ### Change of regular section -/

section ChangeOfSection

/-- A translation identity `t(g) = a(g) s(g)` between two regular maps `s` and `t` from the
quotient to a vector extension, for a regular one-cochain `a` with values in the kernel, holds on
the points `g` over every commutative algebra exactly when it holds at the universal point
`id : D → D`. -/
theorem _root_.TauCeti.CommHopfAlgCat.forall_mapDomain_mul_eq_iff {s t : E →ₐ[R] D}
    (a : Module.Dual R P ⊗[R] D) :
    (∀ (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)),
        BialgHom.mapDomain i.hom (AdditiveGroup.tensorPointsMulEquiv P A
            (Multiplicative.ofAdd (Comodule.pointCochain (Module.Dual R P) g.ofConv a))) *
          toConv (g.ofConv.comp s) = toConv (g.ofConv.comp t)) ↔
      BialgHom.mapDomain i.hom (AdditiveGroup.tensorPointsMulEquiv P (CommAlgCat.of R D)
          (Multiplicative.ofAdd (Comodule.pointCochain (Module.Dual R P) (AlgHom.id R D) a))) *
        toConv s = toConv t := by
  refine ⟨fun ha ↦ ?_, fun ha A g ↦ ?_⟩
  · simpa only [ofConv_toConv, AlgHom.id_comp] using
      ha (CommAlgCat.of R D) (toConv (AlgHom.id R D))
  · -- Naturality in the value algebra transports the universal point to `g`.
    have hg := congrArg (AlgHom.mapValue g.ofConv) ha
    rw [map_mul, ← BialgHom.mapDomain_mapValue_apply, AdditiveGroup.mapValue_tensorPointsMulEquiv,
      Comodule.rTensor_pointCochain, AlgHom.comp_id, AlgHom.mapValue_apply, AlgHom.mapValue_apply,
      ofConv_toConv, ofConv_toConv] at hg
    exact hg

include h in
/-- Two regular sections `s` and `t` of a vector extension differ by a regular one-cochain `a`
with values in the kernel: `t(g) = a(g) s(g)` on the points `g` of the quotient over every
commutative algebra. -/
theorem exists_mapDomain_mul_eq_of_comp_eq_id {s t : E →ₐ[R] D}
    (hs : s.comp p.hom.toAlgHom = AlgHom.id R D) (ht : t.comp p.hom.toAlgHom = AlgHom.id R D) :
    ∃ a : Module.Dual R P ⊗[R] D, ∀ (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)),
      BialgHom.mapDomain i.hom (AdditiveGroup.tensorPointsMulEquiv P A
          (Multiplicative.ofAdd (Comodule.pointCochain (Module.Dual R P) g.ofConv a))) *
        toConv (g.ofConv.comp s) = toConv (g.ofConv.comp t) := by
  -- The difference at the universal point `id : D → D` lies in the kernel; its tensor
  -- coordinates are the cochain.
  let S := h.vectorPointsExtension s hs (CommAlgCat.of R D)
  have hmem : toConv t * (toConv s)⁻¹ ∈ S.inl.range := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv]
    simp [S, hs, ht]
  obtain ⟨x, hx⟩ := hmem
  refine ⟨TensorProduct.comm R D (Module.Dual R P) x.toAdd,
    (forall_mapDomain_mul_eq_iff _).mpr ?_⟩
  rw [Comodule.pointCochain_comm, AlgHom.toLinearMap_id, LinearMap.rTensor_id,
    LinearMap.id_apply, ofAdd_toAdd,
    ← h.vectorPointsExtension_inl s hs, hx, inv_mul_cancel_right]

include h in
/-- Every regular one-cochain `a` with values in the kernel translates a regular section `s` of a
vector extension into a regular section `t`, with `t(g) = a(g) s(g)` on the points `g` of the
quotient over every commutative algebra. With `exists_mapDomain_mul_eq_of_comp_eq_id`, the
regular sections are exactly the translates of one of them by the regular one-cochains. -/
theorem exists_comp_eq_id_and_mapDomain_mul_eq {s : E →ₐ[R] D}
    (hs : s.comp p.hom.toAlgHom = AlgHom.id R D) (a : Module.Dual R P ⊗[R] D) :
    ∃ t : E →ₐ[R] D, t.comp p.hom.toAlgHom = AlgHom.id R D ∧
      ∀ (A : CommAlgCat.{u} R) (g : WithConv (D →ₐ[R] A)),
        BialgHom.mapDomain i.hom (AdditiveGroup.tensorPointsMulEquiv P A
            (Multiplicative.ofAdd (Comodule.pointCochain (Module.Dual R P) g.ofConv a))) *
          toConv (g.ofConv.comp s) = toConv (g.ofConv.comp t) := by
  -- The section `t` is the translate of `s` at the universal point `id : D → D`.
  let S := h.vectorPointsExtension s hs (CommAlgCat.of R D)
  let x : WithConv (E →ₐ[R] D) :=
    S.inl (Multiplicative.ofAdd (Comodule.pointCochain (Module.Dual R P) (AlgHom.id R D) a)) *
      toConv s
  have hx : BialgHom.mapDomain p.hom x = toConv (AlgHom.id R D) := by
    rw [← h.vectorPointsExtension_rightHom s hs (CommAlgCat.of R D), map_mul, S.rightHom_inl,
      one_mul,
      vectorPointsExtension_rightHom, BialgHom.mapDomain_apply, ofConv_toConv, hs]
  rw [BialgHom.mapDomain_apply] at hx
  exact ⟨x.ofConv, WithConv.toConv_injective hx,
    (forall_mapDomain_mul_eq_iff a).mpr (toConv_ofConv x).symm⟩

/-- The regular factor set of a section of a vector extension that is a morphism of group
schemes vanishes. -/
theorem vectorFactorSet_toAlgHom_eq_zero {σ : E ⟶ D} (hσ : p ≫ σ = 𝟙 D) :
    h.vectorFactorSet σ.hom.toAlgHom (toAlgHom_comp_eq_id_of_comp_eq_id hσ) = 0 := by
  let B := CommAlgCat.of R (D ⊗[R] D)
  -- The point map of `σ` is multiplicative, so its factor set is trivial on every pair of points.
  have hmul : ∀ g j : WithConv (D →ₐ[R] B),
      GroupExtension.factorSetFun (h.vectorPointsSection σ.hom.toAlgHom
        (toAlgHom_comp_eq_id_of_comp_eq_id hσ) B) (g, j) = 1 :=
    (GroupExtension.Section.factorSetFun_eq_one_iff _).mpr fun g j ↦ by
      simp only [vectorPointsSection_apply, ← BialgHom.mapDomain_apply σ.hom, map_mul]
  apply Comodule.pointTwoCochain_include_injective (Module.Dual R P)
  rw [map_zero, h.pointTwoCochain_vectorFactorSet _ _ B, hmul, toAdd_one]

variable [Comodule R D (Module.Dual R P)]
  (hconj : ∀ (A : CommAlgCat.{u} R) (e : WithConv (E →ₐ[R] A)) (x : A ⊗[R] Module.Dual R P),
    e * BialgHom.mapDomain i.hom
        (AdditiveGroup.tensorPointsMulEquiv P A (Multiplicative.ofAdd x)) * e⁻¹ =
      BialgHom.mapDomain i.hom (AdditiveGroup.tensorPointsMulEquiv P A (Multiplicative.ofAdd
        (Comodule.endOfPoint (Module.Dual R P) (BialgHom.mapDomain p.hom e).ofConv x))))

include h hconj

/-- The linearity of conjugation on the kernel, stated without reference to a section, gives the
conjugation hypothesis of
`TauCeti.CommHopfAlgCat.IsShortExact.hochschildDifferential_vectorFactorSet` for the point
extensions of every regular section. -/
theorem conjAct_vectorPointsExtension (s : E →ₐ[R] D)
    (hs : s.comp p.hom.toAlgHom = AlgHom.id R D) (A : CommAlgCat.{u} R)
    (e : WithConv (E →ₐ[R] A)) (x : A ⊗[R] Module.Dual R P) :
    (h.vectorPointsExtension s hs A).conjAct e (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd (Comodule.endOfPoint (Module.Dual R P)
        ((h.vectorPointsExtension s hs A).rightHom e).ofConv x) := by
  apply (h.vectorPointsExtension s hs A).inl_injective
  rw [GroupExtension.inl_conjAct_comm, vectorPointsExtension_inl, vectorPointsExtension_inl,
    vectorPointsExtension_rightHom]
  exact hconj A e x

/-- **Change of regular section.** Suppose that the quotient acts on the kernel of a vector
extension through a comodule structure on `P*`: conjugation by a point `e` of the extension acts
on the kernel as the image of `e` in the quotient acts on `P*`. If a regular section `t` is the
translate of a regular section `s` by a regular one-cochain `a`, that is `t(g) = a(g) s(g)` at
the universal point `g = id` of the quotient, then the factor set of `t` is the factor set of `s`
plus the coboundary of `a` for this action. -/
theorem vectorFactorSet_eq_add_hochschildDifferential_of_mapDomain_mul_eq {s t : E →ₐ[R] D}
    (hs : s.comp p.hom.toAlgHom = AlgHom.id R D) (ht : t.comp p.hom.toAlgHom = AlgHom.id R D)
    (a : Module.Dual R P ⊗[R] D)
    (ha : BialgHom.mapDomain i.hom (AdditiveGroup.tensorPointsMulEquiv P (CommAlgCat.of R D)
          (Multiplicative.ofAdd (Comodule.pointCochain (Module.Dual R P) (AlgHom.id R D) a))) *
        toConv s = toConv t) :
    h.vectorFactorSet t ht =
      h.vectorFactorSet s hs + Comodule.hochschildDifferential R D (Module.Dual R P) 1 a := by
  let B := CommAlgCat.of R (D ⊗[R] D)
  have ha' := (forall_mapDomain_mul_eq_iff a).mpr ha
  apply Comodule.pointTwoCochain_include_injective (Module.Dual R P)
  rw [← h.factorSetFun_gauge_pointCochain s hs (h.conjAct_vectorPointsExtension hconj s hs) a B
    (toConv (Algebra.TensorProduct.includeLeft (S := R)))
    (toConv Algebra.TensorProduct.includeRight), h.pointTwoCochain_vectorFactorSet t ht B]
  -- The points of `t` are the gauge of the points of `s`, so the two factor sets have the same
  -- image in the extension.
  refine congrArg Multiplicative.toAdd ((h.vectorPointsExtension s hs B).inl_injective ?_)
  rw [GroupExtension.inl_factorSetFun, vectorPointsExtension_inl,
    ← h.vectorPointsExtension_inl t ht, GroupExtension.inl_factorSetFun]
  simp only [GroupExtension.Section.gauge_apply, vectorPointsExtension_inl,
    vectorPointsSection_apply, ha']

/-- **The factor sets of the regular sections of a vector extension form one cohomology class.**
Suppose that the quotient acts on the kernel through a comodule structure on `P*`: conjugation by
a point `e` of the extension acts on the kernel as the image of `e` in the quotient acts on `P*`.
Then a regular two-cochain `c` is the factor set of some regular section exactly when it differs
from the factor set of a given regular section `s` by a coboundary for this action. -/
theorem exists_vectorFactorSet_eq_iff {s : E →ₐ[R] D}
    (hs : s.comp p.hom.toAlgHom = AlgHom.id R D) (c : (Module.Dual R P ⊗[R] D) ⊗[R] D) :
    (∃ (t : E →ₐ[R] D) (ht : t.comp p.hom.toAlgHom = AlgHom.id R D),
        h.vectorFactorSet t ht = c) ↔
      ∃ a : Module.Dual R P ⊗[R] D,
        c = h.vectorFactorSet s hs +
          Comodule.hochschildDifferential R D (Module.Dual R P) 1 a := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨a, ha⟩ := h.exists_mapDomain_mul_eq_of_comp_eq_id hs ht
    exact ⟨a, h.vectorFactorSet_eq_add_hochschildDifferential_of_mapDomain_mul_eq hconj hs ht a
      ((forall_mapDomain_mul_eq_iff a).mp ha)⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨t, ht, ha⟩ := h.exists_comp_eq_id_and_mapDomain_mul_eq hs a
    exact ⟨t, ht, h.vectorFactorSet_eq_add_hochschildDifferential_of_mapDomain_mul_eq hconj hs ht a
      ((forall_mapDomain_mul_eq_iff a).mp ha)⟩

end ChangeOfSection

end TauCeti.CommHopfAlgCat.IsShortExact
