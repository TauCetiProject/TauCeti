/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.CoordinateIso
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Iso

/-!
# Chosen split maximal tori over a ring

`SplitMaximalTorus R H r` is a closed immersion of the standard rank-`r` split torus into
the affine group with coordinate algebra `H`, maximal on every geometric fiber. It carries
the coordinate morphism itself, rather than an existence assertion. The corresponding Hopf
ideal and its quotient presentation are recovered from that morphism.

Maximality on geometric fibers is essential: maximality merely among tori over the base
does not imply this condition. A chosen split maximal torus does not include a pinning or
trivializations of the root spaces over the base.

Chosen split maximal tori are transported along isomorphisms of coordinate Hopf algebras
(`SplitMaximalTorus.comapOfIso`) and base-changed along ring maps `R → S`
(`SplitMaximalTorus.baseChange`). The base-changed torus is cut out by the base change of the
original defining ideal, and its geometric fibers are geometric fibers of the original torus, so
a torus chosen over `ℤ` specializes to every commutative ring.

Conjugation by a rational point of the torus fixes the torus together with its parametrization, and
every closed subgroup containing the torus.

## Main declarations

* `TauCeti.SplitMaximalTorus`: a chosen split maximal torus of an affine group over a ring.
* `TauCeti.SplitMaximalTorus.isMaximalTorus_definingIdeal`: over a field, a chosen split maximal
  torus is a maximal torus.
* `TauCeti.SplitMaximalTorus.ofSurjective`: construction from a surjective map in unlifted
  finite-rank coordinates and geometric-fiber maximality of its kernel.
* `TauCeti.SplitMaximalTorus.comapOfIso`: transport along an isomorphism of coordinate Hopf
  algebras.
* `TauCeti.SplitMaximalTorus.restrict`: a chosen split maximal torus as a torus of a closed
  subgroup that contains it.
* `TauCeti.SplitMaximalTorus.comapOfIso_innerConjugationIso` and
  `TauCeti.SplitMaximalTorus.conjugate_mapDomain_coordinateMap_eq_self_of_le_definingIdeal`:
  conjugation by a point of the torus fixes the parametrized torus and every closed subgroup
  containing it.
* `TauCeti.SplitMaximalTorus.baseChange`: base change along `R → S`.
* `TauCeti.SplitMaximalTorus.baseChange_coordinateMap_hom_one_tmul`: the base-changed torus
  restricts `1 ⊗ h` to the coefficient image of the restriction of `h`.
* `TauCeti.SplitMaximalTorus.definingIdeal_baseChange`: the base-changed torus is cut out by the
  base change of the defining ideal.
* `TauCeti.SplitMaximalTorus.comapOfIso_baseChange_self`, `baseChange_baseChange` and
  `baseChange_comapOfIso`: base change of tori is trivial along the identity, composes in stages
  and commutes with transport along isomorphisms.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.2.1 and Example 3.2.3.
* The unlifted-coordinate constructor abstracts the construction in
  `TauCeti.Algebra.Lie.G2.ShortRoot.PrimeField.MaximalTorus`.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

/-- A parametrized split maximal torus of an affine group over `R`. The coordinate map is
surjective, expressing a closed immersion, and its defining ideal is maximal as a torus
on every geometric fiber. -/
structure SplitMaximalTorus (R : Type u) [CommRing R]
    (H : CommHopfAlgCat.{u} R) [Algebra.FiniteType R H] (r : ℕ) where
  /-- Restriction of functions to the chosen rank-`r` split torus. -/
  coordinateMap : H ⟶
    (DiagonalizableGroup.coordinateRing R (SplitTorus.characterGroup (ULift.{u} (Fin r)))).obj
  /-- The chosen torus is a closed subgroup. -/
  surjective : Function.Surjective coordinateMap.hom
  /-- The chosen torus is maximal in every geometric fiber. -/
  maximal : ∀ (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k],
    HopfIdeal.IsMaximalTorus k (CommHopfAlgCat.baseChange (K := k) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := k)
        (HopfIdeal.kerOfSurjective coordinateMap.hom surjective))

namespace SplitMaximalTorus

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R}
    [Algebra.FiniteType R H] {r : ℕ}

/-- A chosen split maximal torus is determined by its coordinate map. -/
@[ext]
theorem ext {T U : SplitMaximalTorus R H r} (h : T.coordinateMap = U.coordinateMap) : T = U := by
  cases T
  cases U
  cases h
  rfl

/-- The Hopf ideal cutting out the chosen split maximal torus. -/
noncomputable def definingIdeal (T : SplitMaximalTorus R H r) : HopfIdeal R H :=
  HopfIdeal.kerOfSurjective T.coordinateMap.hom T.surjective

/-- The defining ideal is the kernel of the coordinate map. -/
theorem definingIdeal_def (T : SplitMaximalTorus R H r) :
    T.definingIdeal = HopfIdeal.kerOfSurjective T.coordinateMap.hom T.surjective :=
  (rfl)

/-- A function belongs to the defining ideal exactly when its restriction to the torus is zero. -/
@[simp]
theorem mem_definingIdeal (T : SplitMaximalTorus R H r) (x : H) :
    x ∈ T.definingIdeal ↔ T.coordinateMap.hom x = 0 :=
  HopfIdeal.mem_kerOfSurjective T.coordinateMap.hom T.surjective

/-- The quotient coordinate algebra of the chosen torus is the standard split-torus algebra. -/
noncomputable def coordinateIso (T : SplitMaximalTorus R H r) :
    FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of R H) T.definingIdeal ≅
      DiagonalizableGroup.coordinateRing R (SplitTorus.characterGroup (ULift.{u} (Fin r))) :=
  ObjectProperty.isoMk _
    (CommHopfAlgCat.Hom.quotientKerOfSurjectiveIso T.coordinateMap T.surjective)

/-- The quotient presentation recovers restriction to the torus. -/
@[simp]
theorem mkQuotient_comp_coordinateIso_hom (T : SplitMaximalTorus R H r) :
    FiniteTypeCommHopfAlgCat.mkQuotient (FiniteTypeCommHopfAlgCat.of R H) T.definingIdeal ≫
        T.coordinateIso.hom =
      ObjectProperty.homMk T.coordinateMap :=
  ObjectProperty.hom_ext _ (CommHopfAlgCat.Hom.mkQuotient_comp_quotientKerOfSurjectiveIso_hom _ _)

/-- The closed subgroup defined by the chosen torus is a split torus over the base ring. -/
theorem splitTorus_quotient (T : SplitMaximalTorus R H r) :
    splitTorusCommHopfAlgProperty R
      (FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.of R H) T.definingIdeal) := by
  rw [splitTorusCommHopfAlgProperty_iff]
  exact ⟨r, ⟨T.coordinateIso.symm⟩⟩

/-- The chosen torus is maximal after extension to any algebraically closed field over `R`. -/
theorem isMaximalTorus_geometricFiber (T : SplitMaximalTorus R H r)
    (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k] :
    HopfIdeal.IsMaximalTorus k (CommHopfAlgCat.baseChange (K := k) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := k) T.definingIdeal) :=
  T.maximal k

/-- A chosen split maximal torus of an affine group over a field is a maximal torus. -/
theorem isMaximalTorus_definingIdeal {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k}
    [Algebra.FiniteType k H] (T : SplitMaximalTorus k H r) :
    HopfIdeal.IsMaximalTorus k H T.definingIdeal :=
  HopfIdeal.isMaximalTorus_of_baseChange _ _ (Iso.refl _)
    (splitTorusCommHopfAlgProperty.torus k _ T.splitTorus_quotient) (HopfIdeal.map_id _)
    (T.isMaximalTorus_geometricFiber (AlgebraicClosure k))

section OfSurjective

variable (π : H ⟶ (DiagonalizableGroup.coordinateRing R
    (SplitTorus.characterGroup (Fin r))).obj) (hπ : Function.Surjective π.hom)

/-- Construct a chosen split maximal torus from a surjective coordinate map in unlifted
finite-rank coordinates and maximality of its kernel on every geometric fiber. -/
noncomputable def ofSurjective
    (hmax : ∀ (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k],
      HopfIdeal.IsMaximalTorus k (CommHopfAlgCat.baseChange (K := k) H)
        (CommHopfAlgCat.baseChangeHopfIdeal (K := k) (HopfIdeal.kerOfSurjective π.hom hπ))) :
    SplitMaximalTorus R H r where
  coordinateMap := π ≫ (SplitTorus.uliftCoordinateRingIso R r).hom
  surjective := CommHopfAlgCat.comp_iso_hom_surjective hπ _
  maximal := by
    intro k _ _ _
    rw [CommHopfAlgCat.kerOfSurjective_comp_iso_hom hπ]
    exact hmax k

variable (hmax : ∀ (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k],
    HopfIdeal.IsMaximalTorus k (CommHopfAlgCat.baseChange (K := k) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := k) (HopfIdeal.kerOfSurjective π.hom hπ)))

/-- The coordinate map of `ofSurjective` is the original map followed by universe lifting. -/
@[simp]
theorem ofSurjective_coordinateMap :
    (ofSurjective π hπ hmax).coordinateMap =
      π ≫ (SplitTorus.uliftCoordinateRingIso R r).hom :=
  (rfl)

/-- Reindexing the torus coordinates does not change the defining kernel. -/
@[simp]
theorem definingIdeal_ofSurjective :
    (ofSurjective π hπ hmax).definingIdeal = HopfIdeal.kerOfSurjective π.hom hπ :=
  CommHopfAlgCat.kerOfSurjective_comp_iso_hom hπ _ (ofSurjective π hπ hmax).surjective

end OfSurjective

section ComapOfIso

variable {L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R L]

/-- Transport of a chosen split maximal torus across an isomorphism `e : H ≅ L` of coordinate
Hopf algebras: the torus of `L` becomes a torus of `H` by restricting functions along `e`. -/
noncomputable def comapOfIso (T : SplitMaximalTorus R L r) (e : H ≅ L) :
    SplitMaximalTorus R H r where
  coordinateMap := e.hom ≫ T.coordinateMap
  surjective := by
    rw [CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
    exact T.surjective.comp (ConcreteCategory.bijective_of_isIso e.hom).2
  maximal := by
    intro k _ _ _
    have hker (hs : Function.Surjective (e.hom ≫ T.coordinateMap).hom) :
        HopfIdeal.kerOfSurjective _ hs = T.definingIdeal.comapOfSurjective e.hom.hom
          (ConcreteCategory.bijective_of_isIso e.hom).2 := by
      ext x
      simp [definingIdeal]
    let ek : FiniteTypeCommHopfAlgCat.of k (CommHopfAlgCat.baseChange (K := k) H) ≅
        FiniteTypeCommHopfAlgCat.of k (CommHopfAlgCat.baseChange (K := k) L) :=
      ObjectProperty.isoMk _ ((CommHopfAlgCat.baseChangeFunctor (K := k)).mapIso e)
    rw [hker, CommHopfAlgCat.baseChangeHopfIdeal_comapOfSurjective]
    exact (T.isMaximalTorus_geometricFiber k).comapOfIso ek

/-- The transported torus has coordinate map `e.hom ≫ T.coordinateMap`. -/
@[simp]
theorem comapOfIso_coordinateMap (T : SplitMaximalTorus R L r) (e : H ≅ L) :
    (T.comapOfIso e).coordinateMap = e.hom ≫ T.coordinateMap :=
  (rfl)

/-- The coordinate map of a transported torus is restriction along the bialgebra equivalence
underlying the isomorphism. -/
theorem hom_comapOfIso_coordinateMap (T : SplitMaximalTorus R L r) (e : H ≅ L) :
    (T.comapOfIso e).coordinateMap.hom =
      T.coordinateMap.hom.comp (CommHopfAlgCat.ofIso e).toBialgHom := by
  rw [comapOfIso_coordinateMap, CommHopfAlgCat.hom_comp, CommHopfAlgCat.coe_ofIso]

/-- The defining ideal of the transported torus is the pullback of the original defining ideal
along `e`. -/
@[simp]
theorem definingIdeal_comapOfIso (T : SplitMaximalTorus R L r) (e : H ≅ L) :
    (T.comapOfIso e).definingIdeal =
      T.definingIdeal.comapOfSurjective e.hom.hom
        (ConcreteCategory.bijective_of_isIso e.hom).2 := by
  ext x
  simp

end ComapOfIso

section Restrict

/-- The coordinate map of a chosen split maximal torus vanishes on the defining ideal of every
closed subgroup that contains the torus. -/
private theorem toIdeal_le_ker_coordinateMap (T : SplitMaximalTorus R H r) {I : HopfIdeal R H}
    (hI : I ≤ T.definingIdeal) :
    I.toIdeal ≤ RingHom.ker T.coordinateMap.hom.toAlgHom.toRingHom :=
  fun x hx ↦ (T.mem_definingIdeal x).mp (hI hx)

/-- A chosen split maximal torus `T`, viewed as a split maximal torus of a closed subgroup that
contains it. Containment is `I ≤ T.definingIdeal`, since the order on Hopf ideals reverses
inclusion of closed subgroups. -/
noncomputable def restrict (T : SplitMaximalTorus R H r) (I : HopfIdeal R H)
    (hI : I ≤ T.definingIdeal) : SplitMaximalTorus R (CommHopfAlgCat.quotient H I) r where
  coordinateMap :=
    CommHopfAlgCat.liftQuotient I T.coordinateMap (T.toIdeal_le_ker_coordinateMap hI)
  surjective :=
    CommHopfAlgCat.liftQuotient_surjective_of_surjective I T.coordinateMap _ T.surjective
  maximal := by
    intro k _ _ _
    -- The torus of `G` is the image of the torus of the subgroup, on every geometric fiber.
    have hcomap (hs : Function.Surjective (CommHopfAlgCat.liftQuotient I T.coordinateMap
        (T.toIdeal_le_ker_coordinateMap hI)).hom) :
        (HopfIdeal.kerOfSurjective _ hs).comapOfSurjective (CommHopfAlgCat.mkQuotient H I).hom
          (CommHopfAlgCat.mkQuotient_surjective H I) = T.definingIdeal := by
      ext x
      rw [HopfIdeal.mem_comapOfSurjective, HopfIdeal.mem_kerOfSurjective, mem_definingIdeal]
      exact Eq.congr_left (CommHopfAlgCat.liftQuotient_mk I T.coordinateMap _ x)
    let f : FiniteTypeCommHopfAlgCat.of k (CommHopfAlgCat.baseChange (K := k) H) ⟶
        FiniteTypeCommHopfAlgCat.of k
          (CommHopfAlgCat.baseChange (K := k) (CommHopfAlgCat.quotient H I)) :=
      ObjectProperty.homMk (CommHopfAlgCat.baseChangeMap (K := k) (CommHopfAlgCat.mkQuotient H I))
    refine HopfIdeal.IsMaximalTorus.of_comapOfSurjective f
      (CommHopfAlgCat.baseChangeMap_surjective _ (CommHopfAlgCat.mkQuotient_surjective H I)) ?_
    have hmax := T.isMaximalTorus_geometricFiber k
    rw [← hcomap, CommHopfAlgCat.baseChangeHopfIdeal_comapOfSurjective] at hmax
    exact hmax

/-- The coordinate map of the ambient group factors through the closed subgroup: restricting
functions to the subgroup and then to the torus restricts them to the torus. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_restrict_coordinateMap (T : SplitMaximalTorus R H r) (I : HopfIdeal R H)
    (hI : I ≤ T.definingIdeal) :
    CommHopfAlgCat.mkQuotient H I ≫ (T.restrict I hI).coordinateMap = T.coordinateMap :=
  CommHopfAlgCat.mkQuotient_comp_liftQuotient I T.coordinateMap _

/-- Restricting functions to the closed subgroup and then to the torus restricts them to the
torus. -/
@[simp]
theorem restrict_coordinateMap_mk (T : SplitMaximalTorus R H r) (I : HopfIdeal R H)
    (hI : I ≤ T.definingIdeal) (x : H) :
    (T.restrict I hI).coordinateMap.hom (Ideal.Quotient.mk I.toIdeal x) = T.coordinateMap.hom x :=
  CommHopfAlgCat.liftQuotient_mk I T.coordinateMap _ x

/-- The closed subgroup of the ambient group cut out by the torus of the smaller group is the
original torus. -/
@[simp]
theorem comapOfSurjective_definingIdeal_restrict (T : SplitMaximalTorus R H r) (I : HopfIdeal R H)
    (hI : I ≤ T.definingIdeal) :
    (T.restrict I hI).definingIdeal.comapOfSurjective (Bialgebra.Quotient.mkBialgHom I.toIdeal)
      (Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal) = T.definingIdeal := by
  ext x
  rw [HopfIdeal.mem_comapOfSurjective, mem_definingIdeal, Bialgebra.Quotient.mkBialgHom_apply,
    restrict_coordinateMap_mk, mem_definingIdeal]

end Restrict

section PointConjugation

variable (T : SplitMaximalTorus R H r)
  (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] R))

/-- **Conjugation by a rational point of the torus fixes the parametrized torus**: the torus is
commutative, so the inner automorphism restricts to the identity on it. -/
@[simp↓]
theorem comapOfIso_innerConjugationIso :
    T.comapOfIso (H.innerConjugationIso (BialgHom.mapDomain T.coordinateMap.hom t)) = T := by
  ext1
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  rw [comapOfIso_coordinateMap, CommHopfAlgCat.hom_comp, BialgHom.comp_toAlgHom,
    CommHopfAlgCat.innerConjugationIso_hom_toAlgHom]
  exact T.coordinateMap.hom.comp_pointConjugationAlgHom_mapDomain_of_isCocomm t

/-- Conjugation by a rational point of the torus fixes every closed subgroup containing the torus.
Inclusions of defining ideals reverse inclusions of subgroups. -/
theorem conjugate_mapDomain_coordinateMap_eq_self_of_le_definingIdeal
    {I : HopfIdeal R H} (hI : I ≤ T.definingIdeal) :
    I.conjugate (BialgHom.mapDomain T.coordinateMap.hom t) = I := by
  refine I.conjugate_eq_self_of_mem_quotientPointsSubgroup ?_
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro x hx
  rw [BialgHom.mapDomain_apply_apply, (T.mem_definingIdeal x).mp (hI hx), map_zero]

end PointConjugation

section BaseChange

variable (S : Type u) [CommRing S] [Algebra R S]

/-- The coordinate map of the base-changed torus cuts out the base change of the defining
ideal. -/
private theorem kerOfSurjective_baseChangeMap_comp (T : SplitMaximalTorus R H r)
    (hT : Function.Surjective (CommHopfAlgCat.baseChangeMap (K := S) T.coordinateMap ≫
      (DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso R S
        (SplitTorus.characterGroup (ULift.{u} (Fin r)))).hom).hom) :
    HopfIdeal.kerOfSurjective _ hT = CommHopfAlgCat.baseChangeHopfIdeal (K := S) T.definingIdeal :=
  ((HopfIdeal.map_id _).symm.trans
    (CommHopfAlgCat.map_baseChangeHopfIdeal_kerOfSurjective (Iso.refl _)
      (DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso R S
        (SplitTorus.characterGroup (ULift.{u} (Fin r)))) T.surjective hT
      (by rw [Iso.refl_inv, Category.id_comp]))).symm

/-- **Base change of a chosen split maximal torus** along `R → S`. Its coordinate map is the
base change of the original one, read in the standard split-torus coordinates over `S`; its
geometric fibers are geometric fibers of the original torus. -/
noncomputable def baseChange (T : SplitMaximalTorus R H r) :
    SplitMaximalTorus S (CommHopfAlgCat.baseChange (K := S) H) r where
  coordinateMap := CommHopfAlgCat.baseChangeMap (K := S) T.coordinateMap ≫
    (DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso R S
      (SplitTorus.characterGroup (ULift.{u} (Fin r)))).hom
  surjective := by
    rw [CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
    exact (ConcreteCategory.bijective_of_isIso _).2.comp
      (CommHopfAlgCat.baseChangeMap_surjective _ T.surjective)
  maximal := by
    intro k _ _ _
    let _ : Algebra R k := ((algebraMap S k).comp (algebraMap R S)).toAlgebra
    let _ : IsScalarTower R S k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let e := FiniteTypeCommHopfAlgCat.baseChangeTowerIso (E := S) R k
      ⟨H, (finiteTypeCommHopfAlgProperty_iff H).2 inferInstance⟩
    rw [kerOfSurjective_baseChangeMap_comp, CommHopfAlgCat.baseChangeHopfIdeal_baseChangeHopfIdeal]
    simpa only [e, FiniteTypeCommHopfAlgCat.toBialgHom,
      FiniteTypeCommHopfAlgCat.baseChangeTowerIso_hom_hom] using
      (T.isMaximalTorus_geometricFiber k).comapOfIso e

/-- The base-changed torus has the base-changed coordinate map. -/
@[simp]
theorem baseChange_coordinateMap (T : SplitMaximalTorus R H r) :
    (T.baseChange S).coordinateMap =
      CommHopfAlgCat.baseChangeMap (K := S) T.coordinateMap ≫
        (DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso R S
          (SplitTorus.characterGroup (ULift.{u} (Fin r)))).hom :=
  (rfl)

/-- The base-changed torus restricts `1 ⊗ h` to the restriction of `h` to the original torus,
with its coefficients mapped along `R → S`. -/
theorem baseChange_coordinateMap_hom_one_tmul (T : SplitMaximalTorus R H r) (h : H) :
    (T.baseChange S).coordinateMap.hom (1 ⊗ₜ h) =
      MonoidAlgebra.mapAlgHom _ (Algebra.ofId R S) (T.coordinateMap.hom h) := by
  rw [baseChange_coordinateMap, CommHopfAlgCat.hom_comp, BialgHom.comp_apply,
    CommHopfAlgCat.baseChangeMap_apply_tmul,
    DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso_hom_apply,
    MonoidAlgebra.scalarTensorBialgEquiv_tmul, one_smul]

/-- The defining ideal of the base-changed torus is the base change of the defining ideal. -/
@[simp]
theorem definingIdeal_baseChange (T : SplitMaximalTorus R H r) :
    (T.baseChange S).definingIdeal =
      CommHopfAlgCat.baseChangeHopfIdeal (K := S) T.definingIdeal :=
  kerOfSurjective_baseChangeMap_comp S T (T.baseChange S).surjective

/-- **Base change along the identity is trivial**: the base change of a torus along `R → R`,
transported along `H ≅ R ⊗[R] H`, is the original torus. -/
@[simp]
theorem comapOfIso_baseChange_self (T : SplitMaximalTorus R H r) :
    (T.baseChange R).comapOfIso (CommHopfAlgCat.baseChangeSelfIso H).symm = T := by
  ext1
  ext h : 2
  rw [comapOfIso_coordinateMap, CommHopfAlgCat.hom_comp, BialgHom.comp_apply, Iso.symm_hom,
    CommHopfAlgCat.baseChangeSelfIso_inv_apply, baseChange_coordinateMap_hom_one_tmul,
    Algebra.ofId_self, MonoidAlgebra.mapAlgHom_id, AlgHom.id_apply]

/-- **Base change of tori composes in stages**: for a tower `R → S → S'`, base-changing a torus to
`S` and then to `S'` gives its base change to `S'`, transported along the tower identification
`S' ⊗[S] (S ⊗[R] H) ≅ S' ⊗[R] H`. -/
theorem baseChange_baseChange (S' : Type u) [CommRing S'] [Algebra R S'] [Algebra S S']
    [IsScalarTower R S S'] (T : SplitMaximalTorus R H r) :
    (T.baseChange S).baseChange S' =
      (T.baseChange S').comapOfIso (CommHopfAlgCat.baseChangeTowerIso R S' H) := by
  ext1
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  -- An `S'`-algebra map out of `S' ⊗[S] (S ⊗[R] H)` is determined by the elements `1 ⊗ (1 ⊗ h)`.
  refine Algebra.TensorProduct.ext (Subsingleton.elim _ _)
    (Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun h ↦ ?_))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeRight_apply, BialgHom.coe_toAlgHom]
  rw [baseChange_coordinateMap_hom_one_tmul, comapOfIso_coordinateMap, CommHopfAlgCat.hom_comp,
    BialgHom.comp_apply, CommHopfAlgCat.baseChangeTowerIso_hom_apply, one_smul,
    baseChange_coordinateMap_hom_one_tmul, baseChange_coordinateMap_hom_one_tmul]
  ext m
  simp only [MonoidAlgebra.coeff_mapAlgHom, Algebra.ofId_apply,
    IsScalarTower.algebraMap_apply R S S']

variable {L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R L]

/-- **Base change commutes with transport along isomorphisms**: base-changing a torus transported
along `e : H ≅ L` gives the transport of the base-changed torus along the base change of `e`. -/
theorem baseChange_comapOfIso (T : SplitMaximalTorus R L r) (e : H ≅ L) :
    (T.comapOfIso e).baseChange S =
      (T.baseChange S).comapOfIso ((CommHopfAlgCat.baseChangeFunctor (K := S)).mapIso e) := by
  ext1
  apply _root_.CommHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  -- An `S`-algebra map out of `S ⊗[R] H` is determined by the elements `1 ⊗ h`.
  refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun h ↦ ?_)
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeRight_apply, BialgHom.coe_toAlgHom]
  rw [baseChange_coordinateMap_hom_one_tmul, comapOfIso_coordinateMap, comapOfIso_coordinateMap,
    Functor.mapIso_hom, CommHopfAlgCat.baseChangeFunctor_map]
  simp only [CommHopfAlgCat.hom_comp, BialgHom.comp_apply]
  rw [CommHopfAlgCat.baseChangeMap_apply_tmul, baseChange_coordinateMap_hom_one_tmul]

end BaseChange

end SplitMaximalTorus

end TauCeti
