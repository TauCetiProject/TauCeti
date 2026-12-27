/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.HopfModuleCat.RestrictScalars.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Smooth.Pretorsion.Coinduction
public import TauCeti.CategoryTheory.Abelian.RightDerived.TensorIdentity
public import TauCeti.CategoryTheory.Monoidal.Subcategory
import TauCeti.Algebra.Category.HopfModuleCat.Exact

/-!
# The tensor identity for coinduction between classes of modules over Hopf algebras

Let `f : S → H` be a homomorphism of bialgebras over a field `k`, let `P` be a hereditary pretorsion
class of `H`-modules, and let `Q` be a class of `S`-modules that contains the restrictions of the
modules in `P`. Suppose that both classes contain the trivial module and are closed under tensor
products over `k`. Then restriction `P ⥤ Q` is a monoidal functor. So the tensor identity
`V ⊗ R N ≅ R (V ⊗ N)` holds for its right adjoint `R`, the coinduction, and for every `V` in `P`
with a right dual in `P`. If `Q` is also a hereditary pretorsion class, it holds for the right
derived functors of `R`.

If `H` is a Hopf algebra, `V` is finite-dimensional and the contragredient dual of `V` is in `P`,
then this dual is a right dual of `V` in `P`, by `HopfModuleCat.exactPairingDual` and
`ObjectProperty.exactPairingFullSubcategory`.

An example is the restriction of type-1 modules over a quantum group to its Borel part. Its right
adjoint is quantum induction.

## Main definitions

* `TauCeti.hopfRestriction`, `TauCeti.hopfCoinduction`: restriction and coinduction between classes
  of modules over bialgebras.
* `TauCeti.monoidalHopfRestriction`: the monoidal structure of restriction.
* `TauCeti.hopfCoinductionTensorIdentityIso`: the tensor identity.
* `TauCeti.hopfCoinductionRightDerivedTensorIdentityIso`: the tensor identity for the right derived
  functors.

## Main results

* `TauCeti.δ_hopfRestriction_tmul`: the comparison `Res (M ⊗ N) → Res M ⊗ Res N` is the identity on
  pure tensors.
* `TauCeti.hopfCoinductionTensorIdentityIso_hom_app_tmul_apply_one`: the tensor identity in
  formulas.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., I.3.6, I.4.8.
* H. H. Andersen, P. Polo, K. X. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1--59, for quantum induction.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory MonoidalCategory ObjectProperty BialgebraModule

universe u v w

/-- The ring homomorphism underlying a homomorphism of bialgebras. The functors of restriction and
coinduction in this file are taken along it. -/
abbrev _root_.BialgHom.toRingHom {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Bialgebra R A] [Bialgebra R B] (f : A →ₐc[R] B) : A →+* B :=
  (f : A →ₐ[R] B).toRingHom

variable {k : Type u} [Field k]

section Restriction

variable {S : Type v} {H : Type w} [Ring S] [Ring H] [Bialgebra k S] [Bialgebra k H]
  (f : S →ₐc[k] H)

/-- An additive bijection that commutes with the action, as an isomorphism. -/
private def isoOfSMul {A B : HopfModuleCat k S} (e : A ≃+ B) (he : ∀ (x : S) (a : A),
    e (x • a) = x • e a) : A ≅ B :=
  LinearEquiv.toModuleIso (X₁ := A) (X₂ := B) { e with map_smul' := he }

/-- Restriction of `H`-modules for the ring homomorphism, as an object of `HopfModuleCat k S`. -/
private abbrev res (M : HopfModuleCat k H) : HopfModuleCat k S :=
  (ModuleCat.restrictScalars f.toRingHom).obj (M : ModuleCat.{u} H)

/-- The two restrictions of `H`-modules, for the ring homomorphism and for the homomorphism of
bialgebras, are isomorphic. -/
private def restrictScalarsIsoApp (M : HopfModuleCat k H) :
    (HopfModuleCat.restrictScalars (f : S →ₐ[k] H)).obj M ≅ res f M :=
  isoOfSMul (B := res f M) (HopfModuleCat.restrictScalarsEquiv (f : S →ₐ[k] H) M).toAddEquiv
    fun x m => HopfModuleCat.restrictScalarsEquiv_smul (f : S →ₐ[k] H) M x m

private theorem restrictScalarsIsoApp_hom_apply (M : HopfModuleCat k H)
    (m : (HopfModuleCat.restrictScalars (f : S →ₐ[k] H)).obj M) :
    (restrictScalarsIsoApp f M).hom.hom m =
      HopfModuleCat.restrictScalarsEquiv (f : S →ₐ[k] H) M m :=
  rfl

private theorem restrictScalarsIsoApp_inv_apply (M : HopfModuleCat k H) (m : M) :
    (restrictScalarsIsoApp f M).inv.hom m =
      (HopfModuleCat.restrictScalarsEquiv (f : S →ₐ[k] H) M).symm m :=
  rfl

variable {P : ObjectProperty (HopfModuleCat k H)} {Q : ObjectProperty (HopfModuleCat k S)}
  (h : ∀ M : ModuleCat.{u} H, P M →
    Q ((ModuleCat.restrictScalars f.toRingHom).obj M))

/-- Restriction of scalars along a homomorphism `f : S → H` of bialgebras, as a functor from the
class `P` to the class `Q`. This is `fullSubcategoryRestrictScalars`, between classes of objects of
`HopfModuleCat`, where the tensor product over `k` is available. -/
abbrev hopfRestriction : P.FullSubcategory ⥤ Q.FullSubcategory :=
  fullSubcategoryRestrictScalars (P := P) (Q := Q) f.toRingHom h

variable [Q.IsClosedUnderIsomorphisms]

include h in
private theorem prop_restrictScalars (M : P.FullSubcategory) :
    Q ((HopfModuleCat.restrictScalars (f : S →ₐ[k] H)).obj M.obj) :=
  Q.prop_of_iso (restrictScalarsIsoApp f M.obj).symm (h _ M.property)

private abbrev liftRestriction : P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (P.ι ⋙ HopfModuleCat.restrictScalars (f : S →ₐ[k] H)) (prop_restrictScalars f h)

private def liftRestrictionIso : liftRestriction f h ≅ hopfRestriction f h :=
  NatIso.ofComponents (fun M => Q.isoMk (restrictScalarsIsoApp f M.obj)) fun {M N} φ =>
    Q.hom_ext <| HopfModuleCat.hom_ext <| LinearMap.ext fun m => by
      -- Composites are evaluated by definition.
      change (restrictScalarsIsoApp f N.obj).hom.hom
        (((HopfModuleCat.restrictScalars (f : S →ₐ[k] H)).map φ.hom).hom m) =
          φ.hom.hom ((restrictScalarsIsoApp f M.obj).hom.hom m)
      rw [restrictScalarsIsoApp_hom_apply, restrictScalarsIsoApp_hom_apply]
      exact HopfModuleCat.restrictScalarsEquiv_map (f : S →ₐ[k] H) φ.hom m

variable [P.IsMonoidal] [Q.IsMonoidal]

/-- Restriction of scalars along a homomorphism of bialgebras is a monoidal functor between classes
of modules that contain the trivial module and are closed under tensor products. -/
@[no_expose]
instance monoidalHopfRestriction : (hopfRestriction f h).Monoidal :=
  Functor.Monoidal.transport (liftRestrictionIso f h)

/-- The comparison `Res (M ⊗ N) → Res M ⊗ Res N` is the identity on pure tensors. -/
theorem δ_hopfRestriction_tmul (M N : P.FullSubcategory) (m : M.obj) (n : N.obj) :
    (Functor.OplaxMonoidal.δ (hopfRestriction f h) M N).hom.hom (tmul k H m n) =
      tmul k S (M := ((hopfRestriction f h).obj M).obj) (N := ((hopfRestriction f h).obj N).obj)
        m n := by
  have h1 := Functor.Monoidal.transport_δ (liftRestrictionIso f h) M N
  have h2 : (Functor.OplaxMonoidal.δ (hopfRestriction f h) M N).hom =
      (restrictScalarsIsoApp f (M.obj ⊗ N.obj)).inv ≫
        Functor.OplaxMonoidal.δ (HopfModuleCat.restrictScalars (f : S →ₐ[k] H)) M.obj N.obj ≫
          ((restrictScalarsIsoApp f M.obj).hom ⊗ₘ (restrictScalarsIsoApp f N.obj).hom) :=
    (congrArg (fun φ => φ.hom) h1).trans <| congrArg (fun φ =>
      (restrictScalarsIsoApp f (M.obj ⊗ N.obj)).inv ≫ φ ≫
        ((restrictScalarsIsoApp f M.obj).hom ⊗ₘ (restrictScalarsIsoApp f N.obj).hom))
      (Q.lift_ι_comp_δ_hom P (HopfModuleCat.restrictScalars (f : S →ₐ[k] H))
        (prop_restrictScalars f h) M N)
  have h3 := congrArg (fun φ => φ.hom (tmul k H m n)) h2
  refine h3.trans ?_
  change ((restrictScalarsIsoApp f M.obj).hom ⊗ₘ (restrictScalarsIsoApp f N.obj).hom).hom
    ((Functor.OplaxMonoidal.δ (HopfModuleCat.restrictScalars (f : S →ₐ[k] H)) M.obj N.obj).hom
      ((restrictScalarsIsoApp f (M.obj ⊗ N.obj)).inv.hom (tmul k H m n))) = _
  rw [restrictScalarsIsoApp_inv_apply, HopfModuleCat.δ_restrictScalarsEquiv_symm_tmul,
    HopfModuleCat.tensorHom_tmul, restrictScalarsIsoApp_hom_apply, restrictScalarsIsoApp_hom_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  -- The two sides differ only in the module structures over `k`, which agree by definition.
  rfl

end Restriction

section Exact

variable {H : Type u} [Ring H] [Bialgebra k H] {P : ObjectProperty (HopfModuleCat k H)}
  [IsHereditaryPretorsionClass (A := H) P]

/-- A hereditary pretorsion class of modules over a bialgebra is an abelian category. -/
instance abelianFullSubcategoryHopfModuleCat : Abelian P.FullSubcategory :=
  inferInstanceAs (Abelian (FullSubcategory (C := ModuleCat.{u} H) P))

/-- A hereditary pretorsion class of modules over a bialgebra has enough injectives. -/
instance enoughInjectives_fullSubcategory_hopfModuleCat : EnoughInjectives P.FullSubcategory :=
  IsHereditaryPretorsionClass.enoughInjectives.{0} (A := H) (P := P)

variable [P.IsMonoidal] (V : P.FullSubcategory)

/-- Tensoring with a module in a hereditary pretorsion class preserves epimorphisms in the class. -/
instance preservesEpimorphisms_tensorLeft_fullSubcategory :
    (tensorLeft V).PreservesEpimorphisms where
  preserves f _ := by
    have : P.ι.PreservesEpimorphisms :=
      preservesEpimorphisms_ι_of_isNormalMonoCategory (C := ModuleCat.{u} H) P
    have h : Epi ((tensorLeft V.obj).map (P.ι.map f)) := inferInstance
    exact P.ι.epi_of_epi_map h

/-- Tensoring with a module in a hereditary pretorsion class preserves monomorphisms in the
class. -/
instance preservesMonomorphisms_tensorLeft_fullSubcategory :
    (tensorLeft V).PreservesMonomorphisms where
  preserves f _ := by
    have : P.ι.PreservesMonomorphisms :=
      preservesMonomorphisms_ι_of_isNormalEpiCategory (C := ModuleCat.{u} H) P
    have h : Mono ((tensorLeft V.obj).map (P.ι.map f)) := inferInstance
    exact P.ι.mono_of_mono_map h

end Exact

section TensorIdentity

variable {S : Type v} {H : Type u} [Ring S] [Ring H] [Bialgebra k S] [Bialgebra k H]
  (f : S →ₐc[k] H) {P : ObjectProperty (HopfModuleCat k H)}
  [IsHereditaryPretorsionClass (A := H) P] {Q : ObjectProperty (HopfModuleCat k S)}
  (h : ∀ M : ModuleCat.{u} H, P M →
    Q ((ModuleCat.restrictScalars f.toRingHom).obj M))

variable (P Q) in
/-- Coinduction along a homomorphism `f : S → H` of bialgebras. This is `pretorsionCoinduction`,
between classes of objects of `HopfModuleCat`, where the tensor product over `k` is available. -/
abbrev hopfCoinduction : Q.FullSubcategory ⥤ P.FullSubcategory :=
  pretorsionCoinduction.{0} f.toRingHom P Q

/-- Frobenius reciprocity for `hopfCoinduction`. -/
abbrev hopfCoinductionAdjunction : hopfRestriction f h ⊣ hopfCoinduction f P Q :=
  pretorsionCoinductionAdjunction.{0} f.toRingHom h

variable [P.IsMonoidal] [Q.IsMonoidal] [Q.IsClosedUnderIsomorphisms]

/-- **The tensor identity for coinduction**: `V ⊗ R N ≅ R (V ⊗ N)`, naturally in `N`, where `R` is
the coinduction from `Q` to `P` and `V` is a module in `P` with a right dual in `P`. -/
def hopfCoinductionTensorIdentityIso (V V' : P.FullSubcategory) [ExactPairing V V'] :
    hopfCoinduction f P Q ⋙ tensorLeft V ≅
      tensorLeft ((hopfRestriction f h).obj V) ⋙ hopfCoinduction f P Q :=
  (hopfCoinductionAdjunction f h).tensorIdentityIso V V'

/-- The tensor identity sends `v ⊗ g`, for a map `g : H → N`, to a map with the value `v ⊗ g(1)` at
`1`. -/
theorem hopfCoinductionTensorIdentityIso_hom_app_tmul_apply_one (V V' : P.FullSubcategory)
    [ExactPairing V V'] (N : Q.FullSubcategory) (v : V.obj)
    (g : pretorsionPart.{0} P ((ModuleCat.coextendScalars f.toRingHom).obj N.obj)) :
    (((hopfCoinductionTensorIdentityIso f h V V').hom.app N).hom.hom (tmul k H v g)).val (1 : H) =
      tmul k S (M := ((hopfRestriction f h).obj V).obj) v (g.val (1 : H)) := by
  have h1 :=
    Adjunction.homEquiv_symm_tensorIdentityIso_hom_app (hopfCoinductionAdjunction f h) V V' N
  have h2 := pretorsionCoinductionAdjunction_homEquiv_symm_apply.{0} f.toRingHom h
    ((hopfCoinductionTensorIdentityIso f h V V').hom.app N) (tmul k H v g)
  refine h2.symm.trans ((congrArg (fun φ => φ.hom.hom (tmul k H v g)) h1).trans ?_)
  -- The steps are given as terms, since the carrier of `(hopfCoinduction f P Q).obj N` is a type of
  -- maps `H → N` only by definition.
  have h3 := δ_hopfRestriction_tmul f h V ((hopfCoinduction f P Q).obj N) v g
  have h4 := HopfModuleCat.whiskerLeft_tmul (M := ((hopfRestriction f h).obj V).obj)
    ((hopfCoinductionAdjunction f h).counit.app N).hom v g
  have h5 := pretorsionCoinductionAdjunction_counit_app_apply.{0} _ h N g
  exact (congrArg (((hopfRestriction f h).obj V).obj ◁
    ((hopfCoinductionAdjunction f h).counit.app N).hom).hom h3).trans
      (h4.trans (congrArg (tmul k S (M := ((hopfRestriction f h).obj V).obj) v) h5))

/-- Coinduction is an additive functor. -/
instance additive_hopfCoinduction : (hopfCoinduction f P Q).Additive :=
  have h0 : Functor.Additive (C := FullSubcategory (C := ModuleCat.{u} S) Q)
    (D := FullSubcategory (C := ModuleCat.{u} H) P)
      (pretorsionCoinduction.{0} f.toRingHom P Q) := inferInstance
  ⟨h0.map_add⟩

end TensorIdentity

section RightDerived

variable {S H : Type u} [Ring S] [Ring H] [Bialgebra k S] [Bialgebra k H] (f : S →ₐc[k] H)
  {P : ObjectProperty (HopfModuleCat k H)} [IsHereditaryPretorsionClass (A := H) P]
  {Q : ObjectProperty (HopfModuleCat k S)} [IsHereditaryPretorsionClass (A := S) Q]
  (h : ∀ M : ModuleCat.{u} H, P M → Q ((ModuleCat.restrictScalars f.toRingHom).obj M))
  [P.IsMonoidal] [Q.IsMonoidal]

/-- **The tensor identity for the derived functors of coinduction**: `V ⊗ Rⁿ N ≅ Rⁿ (V ⊗ N)`,
naturally in `N`, where `R` is the coinduction from `Q` to `P` and `V` is a module in `P` with a
right dual in `P`. -/
def hopfCoinductionRightDerivedTensorIdentityIso (V V' : P.FullSubcategory) [ExactPairing V V']
    (n : ℕ) :
    (hopfCoinduction f P Q).rightDerived n ⋙ tensorLeft V ≅
      tensorLeft ((hopfRestriction f h).obj V) ⋙ (hopfCoinduction f P Q).rightDerived n :=
  -- A class closed under submodules is closed under isomorphisms.
  haveI : Q.IsClosedUnderIsomorphisms :=
    inferInstanceAs (ObjectProperty.IsClosedUnderIsomorphisms (C := ModuleCat.{u} S) Q)
  (hopfCoinductionAdjunction f h).rightDerivedTensorIdentityIso V V' n

end RightDerived

end TauCeti
