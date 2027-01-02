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
public import TauCeti.Algebra.TensorProduct.BaseChange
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
(`SplitMaximalTorus.comapOfIso`), reparametrized by automorphisms of the character lattice
(`SplitMaximalTorus.reindex`) and base-changed along ring maps `R → S`
(`SplitMaximalTorus.baseChange`). The base-changed torus is cut out by the base change of the
original defining ideal, and its geometric fibers are geometric fibers of the original torus, so
a torus chosen over `ℤ` specializes to every commutative ring.

Conjugation by a rational point of the torus fixes the torus together with its parametrization, and
every closed subgroup containing the torus.

## Main declarations

* `TauCeti.SplitMaximalTorus`: a chosen split maximal torus of an affine group over a ring.
* `TauCeti.SplitMaximalTorus.ofSurjective`: construction from a surjective map in unlifted
  finite-rank coordinates and geometric-fiber maximality of its kernel.
* `TauCeti.SplitMaximalTorus.comapOfIso`: transport along an isomorphism of coordinate Hopf
  algebras.
* `TauCeti.SplitMaximalTorus.reindex`: reparametrization by an automorphism of the character
  lattice.
* `TauCeti.SplitMaximalTorus.definingIdeal_reindex`: reparametrization does not change the closed
  subgroup.
* `TauCeti.SplitMaximalTorus.reindex_injective`: over a nontrivial ring, distinct lattice
  automorphisms give distinct reparametrizations.
* `TauCeti.SplitMaximalTorus.definingIdeal_eq_iff_exists_reindex_eq`: over a base with connected
  prime spectrum, two parametrized tori cut out the same closed subgroup exactly when one is a
  reparametrization of the other.
* `TauCeti.SplitMaximalTorus.comapOfIso_refl` and `comapOfIso_comapOfIso`: transport of tori is
  contravariantly functorial.
* `TauCeti.SplitMaximalTorus.comapOfIso_trans_eq_reindex` and `comapOfIso_symm_eq_reindex`:
  isomorphisms which match tori up to reparametrization compose and have inverses.
* `TauCeti.SplitMaximalTorus.reindex_refl`, `reindex_reindex` and `comapOfIso_reindex`:
  reparametrization is trivial along the identity, composes, and commutes with transport along
  isomorphisms.
* `TauCeti.SplitMaximalTorus.comapOfIso_innerConjugationIso` and
  `TauCeti.SplitMaximalTorus.conjugate_mapDomain_coordinateMap_eq_self_of_le_definingIdeal`:
  conjugation by a point of the torus fixes the parametrized torus and every closed subgroup
  containing it.
* `TauCeti.SplitMaximalTorus.baseChange`: base change along `R → S`.
* `TauCeti.SplitMaximalTorus.baseChange_coordinateMap_hom_one_tmul`: the base-changed torus
  restricts `1 ⊗ h` to the coefficient image of the restriction of `h`, so its coordinate map is
  the base change of the original one (`TauCeti.SplitMaximalTorus.hom_baseChange_coordinateMap`).
* `TauCeti.SplitMaximalTorus.baseChange_coordinateMap_hom_smul`: the coordinate map of the
  base-changed torus commutes with the automorphisms of `S` over `R`.
* `TauCeti.SplitMaximalTorus.definingIdeal_baseChange`: the base-changed torus is cut out by the
  base change of the defining ideal.
* `TauCeti.SplitMaximalTorus.comapOfIso_baseChange_self`, `baseChange_baseChange`,
  `baseChange_comapOfIso` and `baseChange_reindex`: base change of tori is trivial along the
  identity, composes in stages and commutes with transport along isomorphisms and with
  reparametrization.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 3.2.1 and Example 3.2.3.
* The unlifted-coordinate constructor abstracts the construction in
  `TauCeti.Algebra.Lie.G2.ShortRoot.PrimeField.MaximalTorus`.
-/

public section

open CategoryTheory
open scoped TensorProduct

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

/-- The defining ideal of the chosen torus is the kernel of its coordinate map. -/
theorem definingIdeal_eq_kerOfSurjective (T : SplitMaximalTorus R H r) :
    T.definingIdeal = HopfIdeal.kerOfSurjective T.coordinateMap.hom T.surjective := (rfl)

/-- A function belongs to the defining ideal exactly when its restriction to the torus is zero. -/
@[simp]
theorem mem_definingIdeal (T : SplitMaximalTorus R H r) (x : H) :
    x ∈ T.definingIdeal ↔ T.coordinateMap.hom x = 0 :=
  HopfIdeal.mem_kerOfSurjective T.coordinateMap.hom T.surjective

/-- A homomorphism which restricts to an endomorphism of the torus maps the defining ideal into
itself. -/
theorem map_mem_definingIdeal (T : SplitMaximalTorus R H r) {f : H →ₐc[R] H}
    {θ : MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐc[R]
      MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))}
    (hf : T.coordinateMap.hom.comp f = θ.comp T.coordinateMap.hom) {x : H}
    (hx : x ∈ T.definingIdeal) : f x ∈ T.definingIdeal := by
  rw [mem_definingIdeal] at hx ⊢
  rw [← BialgHom.comp_apply, hf, BialgHom.comp_apply, hx, map_zero]

/-- A homomorphism which acts on the characters of the torus through `φ` maps a function which
restricts to the character `x` to a function which restricts to the character `φ x`. -/
theorem coordinateMap_apply_eq_single_of_comp_eq (T : SplitMaximalTorus R H r) {f : H →ₐc[R] H}
    {φ : (ULift.{u} (Fin r) →₀ ℤ) →+ (ULift.{u} (Fin r) →₀ ℤ)}
    (hf : T.coordinateMap.hom.comp f =
      (MonoidAlgebra.mapDomainBialgHom R φ.toMultiplicative).comp T.coordinateMap.hom)
    {h : H} {x : ULift.{u} (Fin r) →₀ ℤ}
    (hh : T.coordinateMap.hom h = MonoidAlgebra.single (.ofAdd x) 1) :
    T.coordinateMap.hom (f h) = MonoidAlgebra.single (.ofAdd (φ x)) 1 := by
  rw [← BialgHom.comp_apply, hf, BialgHom.comp_apply, hh]
  -- `SplitTorus.characterGroup` bundles the group `ℤʳ` of characters, so `rw` does not apply.
  exact MonoidAlgebra.mapDomainBialgHom_single ..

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

/-- The class of a function on the group modulo the ideal of `T` is the image of its restriction to
`T` under the inverse of `TauCeti.SplitMaximalTorus.coordinateIso`. -/
@[simp]
theorem coordinateIso_inv_coordinateMap_apply (T : SplitMaximalTorus R H r) (h : H) :
    T.coordinateIso.inv.hom.hom (T.coordinateMap.hom h) =
      (CommHopfAlgCat.mkQuotient H T.definingIdeal).hom h :=
  -- By definition `T.coordinateIso` is `quotientKerOfSurjectiveIso` for `T.coordinateMap`, bundled
  -- as an isomorphism of Hopf algebras of finite type, and `T.definingIdeal` is the kernel of
  -- `T.coordinateMap` (`definingIdeal_eq_kerOfSurjective`).
  congr($(CommHopfAlgCat.Hom.comp_quotientKerOfSurjectiveIso_inv
    T.coordinateMap T.surjective).hom h)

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

/-- Transport along the identity does not change a torus. -/
@[simp]
theorem comapOfIso_refl (T : SplitMaximalTorus R H r) : T.comapOfIso (Iso.refl H) = T :=
  ext (by rw [comapOfIso_coordinateMap, Iso.refl_hom, Category.id_comp])

/-- **Transport of tori is contravariantly functorial**: transport along `e : H ≅ L` and then
along `f : K ≅ H` is transport along the composite `K ≅ L`. -/
@[simp]
theorem comapOfIso_comapOfIso {K : CommHopfAlgCat.{u} R} [Algebra.FiniteType R K]
    (T : SplitMaximalTorus R L r) (e : H ≅ L) (f : K ≅ H) :
    (T.comapOfIso e).comapOfIso f = T.comapOfIso (f ≪≫ e) :=
  ext (by simp only [comapOfIso_coordinateMap, Iso.trans_hom, Category.assoc])

end ComapOfIso

section Reindex

/-- **Reparametrization of a split maximal torus** by an automorphism `φ` of the character lattice.
The closed subgroup is unchanged, and the character with coordinates `χ` gets the coordinates
`φ χ`. -/
noncomputable def reindex (T : SplitMaximalTorus R H r)
    (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)) : SplitMaximalTorus R H r where
  coordinateMap := T.coordinateMap ≫ (SplitTorus.characterCoordinateRingIso R φ).hom
  surjective := CommHopfAlgCat.comp_iso_hom_surjective T.surjective _
  maximal := by
    intro k _ _ _
    rw [CommHopfAlgCat.kerOfSurjective_comp_iso_hom T.surjective]
    exact T.maximal k

variable (T : SplitMaximalTorus R H r)
  (φ ψ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ))

/-- The coordinate map of the reparametrized torus is the original one, followed by the coordinate
automorphism of `φ`. -/
@[simp]
theorem reindex_coordinateMap :
    (T.reindex φ).coordinateMap =
      T.coordinateMap ≫ (SplitTorus.characterCoordinateRingIso R φ).hom :=
  (rfl)

/-- Reparametrization does not change the closed subgroup. -/
@[simp]
theorem definingIdeal_reindex : (T.reindex φ).definingIdeal = T.definingIdeal :=
  CommHopfAlgCat.kerOfSurjective_comp_iso_hom T.surjective _ (T.reindex φ).surjective

/-- Reparametrization by the identity does nothing. -/
@[simp]
theorem reindex_refl : T.reindex (AddEquiv.refl _) = T :=
  ext (by rw [reindex_coordinateMap, SplitTorus.characterCoordinateRingIso_refl, Iso.refl_hom,
    Category.comp_id])

/-- Reparametrization by `φ` and then by `ψ` is reparametrization by the composite. -/
@[simp]
theorem reindex_reindex : (T.reindex φ).reindex ψ = T.reindex (φ.trans ψ) :=
  ext (by simp only [reindex_coordinateMap, SplitTorus.characterCoordinateRingIso_trans,
    Iso.trans_hom, Category.assoc])

/-- Over a nontrivial ring, distinct automorphisms of the character lattice give distinct
reparametrizations of a split maximal torus. -/
theorem reindex_injective [Nontrivial R] : Function.Injective T.reindex := by
  intro φ ψ h
  have := ConcreteCategory.epi_of_surjective _ T.surjective
  exact SplitTorus.characterCoordinateRingIso_injective R <| Iso.ext <|
    (cancel_epi T.coordinateMap).mp <| by
      simpa only [reindex_coordinateMap] using congrArg coordinateMap h

/-- Over a nontrivial ring, two reparametrizations of a split maximal torus are equal exactly when
the lattice automorphisms are. -/
@[simp]
theorem reindex_inj [Nontrivial R]
    {φ ψ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)} :
    T.reindex φ = T.reindex ψ ↔ φ = ψ :=
  T.reindex_injective.eq_iff

/-- **Two parametrized split maximal tori cut out the same closed subgroup exactly when they differ
by an automorphism of the character lattice**, over a base with connected prime spectrum. -/
theorem definingIdeal_eq_iff_exists_reindex_eq [ConnectedSpace (PrimeSpectrum R)]
    {T U : SplitMaximalTorus R H r} :
    T.definingIdeal = U.definingIdeal ↔ ∃ φ, T.reindex φ = U := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := SplitTorus.characterCoordinateRingIso_surjective R
      ((CommHopfAlgCat.Hom.quotientIsoOfKerOfSurjectiveEq T.coordinateMap T.surjective
        T.definingIdeal_eq_kerOfSurjective.symm).symm ≪≫
          CommHopfAlgCat.Hom.quotientIsoOfKerOfSurjectiveEq U.coordinateMap U.surjective
            (U.definingIdeal_eq_kerOfSurjective.symm.trans h.symm))
    refine ⟨φ, ext ?_⟩
    rw [reindex_coordinateMap, hφ, Iso.trans_hom, Iso.symm_hom,
      CommHopfAlgCat.Hom.comp_quotientIsoOfKerOfSurjectiveEq_inv_assoc,
      CommHopfAlgCat.Hom.mkQuotient_comp_quotientIsoOfKerOfSurjectiveEq_hom]
  · rintro ⟨φ, rfl⟩
    exact (T.definingIdeal_reindex φ).symm

/-- Reparametrization commutes with transport along isomorphisms. -/
theorem comapOfIso_reindex {L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R L]
    (T : SplitMaximalTorus R L r) (e : H ≅ L) :
    (T.reindex φ).comapOfIso e = (T.comapOfIso e).reindex φ :=
  ext (by simp only [comapOfIso_coordinateMap, reindex_coordinateMap, Category.assoc])

/-- If `σ` transports `T` to the reparametrization of `U` by `φ`, and `τ` transports `U` to that of
`V` by `ψ`, then the composite `τ ≪≫ σ` transports `T` to the reparametrization of `V` by
`ψ.trans φ`. -/
theorem comapOfIso_trans_eq_reindex {K L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R K]
    [Algebra.FiniteType R L] {T : SplitMaximalTorus R L r} {U : SplitMaximalTorus R H r}
    {V : SplitMaximalTorus R K r} {φ ψ} {σ : H ≅ L} {τ : K ≅ H}
    (hσ : T.comapOfIso σ = U.reindex φ) (hτ : U.comapOfIso τ = V.reindex ψ) :
    T.comapOfIso (τ ≪≫ σ) = V.reindex (ψ.trans φ) := by
  rw [← comapOfIso_comapOfIso, hσ, comapOfIso_reindex, hτ, reindex_reindex]

/-- If `σ` transports `T` to the reparametrization of `U` by `φ`, then its inverse transports `U` to
the reparametrization of `T` by `φ.symm`. -/
theorem comapOfIso_symm_eq_reindex {L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R L]
    {T : SplitMaximalTorus R L r} {U : SplitMaximalTorus R H r} {φ} {σ : H ≅ L}
    (hσ : T.comapOfIso σ = U.reindex φ) : U.comapOfIso σ.symm = T.reindex φ.symm := by
  have h := congrArg (fun V : SplitMaximalTorus R H r ↦ (V.comapOfIso σ.symm).reindex φ.symm) hσ
  simpa only [comapOfIso_comapOfIso, comapOfIso_reindex, reindex_reindex, Iso.symm_self_id,
    comapOfIso_refl, AddEquiv.self_trans_symm, reindex_refl] using h.symm

end Reindex

section PointConjugation

variable (T : SplitMaximalTorus R H r)
  (t : WithConv (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[R] R))

/-- Transport along the inner automorphism of a rational point `g` of the group conjugates the
closed subgroup of the torus by `g`. -/
@[simp↓]
theorem definingIdeal_comapOfIso_innerConjugationIso (g : WithConv (H →ₐ[R] R)) :
    (T.comapOfIso (H.innerConjugationIso g)).definingIdeal = T.definingIdeal.conjugate g := by
  simp only [definingIdeal_comapOfIso, CommHopfAlgCat.innerConjugationIso_hom_hom,
    ← HopfIdeal.conjugate_eq_comapOfSurjective]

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
-- Match the point before `simp` rewrites `BialgHom.mapDomain` to a composite of algebra maps.
@[simp↓]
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
    rw [kerOfSurjective_baseChangeMap_comp]
    exact HopfIdeal.isMaximalTorus_baseChangeHopfIdeal_baseChangeHopfIdeal_iff k |>.mpr
      (T.isMaximalTorus_geometricFiber k)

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

/-- The base-changed torus is given by the base change `BialgHom.monoidAlgebraBaseChange` of its
coordinate map. -/
theorem hom_baseChange_coordinateMap (T : SplitMaximalTorus R H r) :
    (T.baseChange S).coordinateMap.hom = T.coordinateMap.hom.monoidAlgebraBaseChange S :=
  BialgHom.coe_toAlgHom_injective <| Algebra.TensorProduct.ext_ring <| AlgHom.ext fun h ↦
    (T.baseChange_coordinateMap_hom_one_tmul S h).trans (by simp)

/-- The coordinate map of the base-changed torus commutes with the automorphisms of `S` over `R`,
which act on the monoid algebra over `S` through the coefficients. -/
theorem baseChange_coordinateMap_hom_smul (T : SplitMaximalTorus R H r) (σ : S ≃ₐ[R] S)
    (z : S ⊗[R] H) : (T.baseChange S).coordinateMap.hom (σ • z) =
      MonoidAlgebra.mapAlgHom _ (σ : S →ₐ[R] S) ((T.baseChange S).coordinateMap.hom z) := by
  let g : MonoidAlgebra S (SplitTorus.characterGroup (ULift.{u} (Fin r))) →ₛₗ[σ.toRingHom]
      MonoidAlgebra S (SplitTorus.characterGroup (ULift.{u} (Fin r))) :=
    { toFun := MonoidAlgebra.mapAlgHom _ (σ : S →ₐ[R] S)
      map_add' := map_add _
      map_smul' := fun c x ↦ by ext; simp }
  have hg (x) : g x = MonoidAlgebra.mapAlgHom _ (σ : S →ₐ[R] S) x := rfl
  refine ScalarAut.map_smul_eq_of_forall_one_tmul σ
    (T.baseChange S).coordinateMap.hom.toAlgHom.toLinearMap g (fun a ↦ ?_) z
  rw [AlgHom.toLinearMap_apply, BialgHom.coe_toAlgHom, baseChange_coordinateMap_hom_one_tmul, hg]
  ext
  simp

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

/-- **Base change commutes with reparametrization** by an automorphism of the character lattice. -/
theorem baseChange_reindex (T : SplitMaximalTorus R H r)
    (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)) :
    (T.reindex φ).baseChange S = (T.baseChange S).reindex φ := by
  ext1
  have hcomp : CommHopfAlgCat.baseChangeMap (K := S)
      (T.coordinateMap ≫ (SplitTorus.characterCoordinateRingIso R φ).hom) =
        CommHopfAlgCat.baseChangeMap (K := S) T.coordinateMap ≫
          CommHopfAlgCat.baseChangeMap (K := S) (SplitTorus.characterCoordinateRingIso R φ).hom :=
    by rw [← CommHopfAlgCat.baseChangeFunctor_map, Functor.map_comp,
      CommHopfAlgCat.baseChangeFunctor_map, CommHopfAlgCat.baseChangeFunctor_map]
  rw [baseChange_coordinateMap, reindex_coordinateMap, reindex_coordinateMap,
    baseChange_coordinateMap, hcomp, SplitTorus.characterCoordinateRingIso_hom,
    SplitTorus.characterCoordinateRingIso_hom, Category.assoc, Category.assoc,
    DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso_hom_naturality]

end BaseChange

end SplitMaximalTorus

end TauCeti
