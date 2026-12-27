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

* `TauCeti.μ_hopfRestriction_tmul`, `TauCeti.δ_hopfRestriction_tmul`: the comparisons between
  `Res M ⊗ Res N` and `Res (M ⊗ N)` are the identity on pure tensors.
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

variable {k : Type u} [Field k]

section Restriction

variable {S : Type v} {H : Type w} [Ring S] [Ring H] [Bialgebra k S] [Bialgebra k H]
  (f : S →ₐc[k] H)

variable {P : ObjectProperty (HopfModuleCat k H)} {Q : ObjectProperty (HopfModuleCat k S)}
  (h : ∀ M : ModuleCat.{u} H, P M →
    Q ((ModuleCat.restrictScalars (f : S →+* H)).obj M))

/-- Restriction of scalars along a homomorphism `f : S → H` of bialgebras, as a functor from the
class `P` to the class `Q`. This is `fullSubcategoryRestrictScalars`, between classes of objects of
`HopfModuleCat`, where the tensor product over `k` is available. -/
abbrev hopfRestriction : P.FullSubcategory ⥤ Q.FullSubcategory :=
  fullSubcategoryRestrictScalars (P := P) (Q := Q) (f : S →+* H) h

variable [P.IsMonoidal] [Q.IsMonoidal]

/-- Restriction of scalars along a homomorphism of bialgebras is a monoidal functor between classes
of modules that contain the trivial module and are closed under tensor products. The structure is
the lift of the one for all modules, `HopfModuleCat.restrictScalarsMonoidal`. -/
@[no_expose]
instance monoidalHopfRestriction : (hopfRestriction f h).Monoidal :=
  Q.monoidalLift (P.ι ⋙ HopfModuleCat.restrictScalars (f : S →ₐ[k] H))
    fun M => h M.obj M.property

/-- The unit comparison of restriction from `P` to `Q` is that of restriction for all modules. -/
theorem ε_hopfRestriction_hom : (Functor.LaxMonoidal.ε (hopfRestriction f h)).hom =
    Functor.LaxMonoidal.ε (HopfModuleCat.restrictScalars (f : S →ₐ[k] H)) :=
  Q.lift_ι_comp_ε_hom P (HopfModuleCat.restrictScalars (f : S →ₐ[k] H))
    fun M => h M.obj M.property

/-- The inverse unit comparison of restriction from `P` to `Q` is that of restriction for all
modules. -/
theorem η_hopfRestriction_hom : (Functor.OplaxMonoidal.η (hopfRestriction f h)).hom =
    Functor.OplaxMonoidal.η (HopfModuleCat.restrictScalars (f : S →ₐ[k] H)) :=
  Q.lift_ι_comp_η_hom P (HopfModuleCat.restrictScalars (f : S →ₐ[k] H))
    fun M => h M.obj M.property

/-- The tensor comparison of restriction from `P` to `Q` is that of restriction for all modules. -/
theorem μ_hopfRestriction_hom (M N : P.FullSubcategory) :
    (Functor.LaxMonoidal.μ (hopfRestriction f h) M N).hom =
      Functor.LaxMonoidal.μ (HopfModuleCat.restrictScalars (f : S →ₐ[k] H)) M.obj N.obj :=
  Q.lift_ι_comp_μ_hom P (HopfModuleCat.restrictScalars (f : S →ₐ[k] H))
    (fun M => h M.obj M.property) M N

/-- The inverse tensor comparison of restriction from `P` to `Q` is that of restriction for all
modules. -/
theorem δ_hopfRestriction_hom (M N : P.FullSubcategory) :
    (Functor.OplaxMonoidal.δ (hopfRestriction f h) M N).hom =
      Functor.OplaxMonoidal.δ (HopfModuleCat.restrictScalars (f : S →ₐ[k] H)) M.obj N.obj :=
  Q.lift_ι_comp_δ_hom P (HopfModuleCat.restrictScalars (f : S →ₐ[k] H))
    (fun M => h M.obj M.property) M N

-- The next two lemmas are not `simp` lemmas: `simp` unfolds `(hopfRestriction f h).obj M` in the
-- implicit types on the left-hand side, so they are not in simp normal form.
/-- The comparison `Res M ⊗ Res N → Res (M ⊗ N)` is the identity on pure tensors. -/
theorem μ_hopfRestriction_tmul (M N : P.FullSubcategory) (m : M.obj) (n : N.obj) :
    (Functor.LaxMonoidal.μ (hopfRestriction f h) M N).hom.hom
      (tmul k S (M := ((hopfRestriction f h).obj M).obj) (N := ((hopfRestriction f h).obj N).obj)
        m n) = tmul k H m n := by
  rw [μ_hopfRestriction_hom]
  -- The casts between a module and its restriction are along an equality that holds by definition.
  exact (HopfModuleCat.restrictScalarsEquiv_apply (f : S →ₐ[k] H) (M.obj ⊗ N.obj) _).symm.trans
    ((HopfModuleCat.restrictScalarsEquiv_μ_tmul f M.obj N.obj m n).trans
      (congrArg₂ (tmul k H) (HopfModuleCat.restrictScalarsEquiv_apply (f : S →ₐ[k] H) M.obj m)
        (HopfModuleCat.restrictScalarsEquiv_apply (f : S →ₐ[k] H) N.obj n)))

/-- The comparison `Res (M ⊗ N) → Res M ⊗ Res N` is the identity on pure tensors. -/
theorem δ_hopfRestriction_tmul (M N : P.FullSubcategory) (m : M.obj) (n : N.obj) :
    (Functor.OplaxMonoidal.δ (hopfRestriction f h) M N).hom.hom (tmul k H m n) =
      tmul k S (M := ((hopfRestriction f h).obj M).obj) (N := ((hopfRestriction f h).obj N).obj)
        m n := by
  rw [δ_hopfRestriction_hom]
  have e := HopfModuleCat.δ_restrictScalarsEquiv_symm_tmul f M.obj N.obj m n
  -- As above, the casts are along an equality that holds by definition.
  simp only [HopfModuleCat.restrictScalarsEquiv_symm_apply] at e
  exact e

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

/-- Tensoring on the right with a module in a hereditary pretorsion class preserves epimorphisms in
the class. -/
instance preservesEpimorphisms_tensorRight_fullSubcategory :
    (tensorRight V).PreservesEpimorphisms where
  preserves f _ := by
    have : P.ι.PreservesEpimorphisms :=
      preservesEpimorphisms_ι_of_isNormalMonoCategory (C := ModuleCat.{u} H) P
    have h : Epi ((tensorRight V.obj).map (P.ι.map f)) := inferInstance
    exact P.ι.epi_of_epi_map h

/-- Tensoring on the right with a module in a hereditary pretorsion class preserves monomorphisms in
the class. -/
instance preservesMonomorphisms_tensorRight_fullSubcategory :
    (tensorRight V).PreservesMonomorphisms where
  preserves f _ := by
    have : P.ι.PreservesMonomorphisms :=
      preservesMonomorphisms_ι_of_isNormalEpiCategory (C := ModuleCat.{u} H) P
    have h : Mono ((tensorRight V.obj).map (P.ι.map f)) := inferInstance
    exact P.ι.mono_of_mono_map h

end Exact

section TensorIdentity

variable {S : Type v} {H : Type u} [Ring S] [Ring H] [Bialgebra k S] [Bialgebra k H]
  (f : S →ₐc[k] H) {P : ObjectProperty (HopfModuleCat k H)}
  [IsHereditaryPretorsionClass (A := H) P] {Q : ObjectProperty (HopfModuleCat k S)}
  (h : ∀ M : ModuleCat.{u} H, P M →
    Q ((ModuleCat.restrictScalars (f : S →+* H)).obj M))

variable (P Q) in
/-- Coinduction along a homomorphism `f : S → H` of bialgebras. This is `pretorsionCoinduction`,
between classes of objects of `HopfModuleCat`, where the tensor product over `k` is available. -/
abbrev hopfCoinduction : Q.FullSubcategory ⥤ P.FullSubcategory :=
  pretorsionCoinduction.{0} (f : S →+* H) P Q

/-- Frobenius reciprocity for `hopfCoinduction`. -/
abbrev hopfCoinductionAdjunction : hopfRestriction f h ⊣ hopfCoinduction f P Q :=
  pretorsionCoinductionAdjunction.{0} (f : S →+* H) h

variable [P.IsMonoidal] [Q.IsMonoidal]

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
    (g : pretorsionPart.{0} P ((ModuleCat.coextendScalars (f : S →+* H)).obj N.obj)) :
    (((hopfCoinductionTensorIdentityIso f h V V').hom.app N).hom.hom (tmul k H v g)).val (1 : H) =
      tmul k S (M := ((hopfRestriction f h).obj V).obj) v (g.val (1 : H)) := by
  have h1 :=
    Adjunction.homEquiv_symm_tensorIdentityIso_hom_app (hopfCoinductionAdjunction f h) V V' N
  have h2 := pretorsionCoinductionAdjunction_homEquiv_symm_apply.{0} (f : S →+* H) h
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
      (pretorsionCoinduction.{0} (f : S →+* H) P Q) := inferInstance
  ⟨h0.map_add⟩

end TensorIdentity

section RightDerived

variable {S H : Type u} [Ring S] [Ring H] [Bialgebra k S] [Bialgebra k H] (f : S →ₐc[k] H)
  {P : ObjectProperty (HopfModuleCat k H)} [IsHereditaryPretorsionClass (A := H) P]
  {Q : ObjectProperty (HopfModuleCat k S)} [IsHereditaryPretorsionClass (A := S) Q]
  (h : ∀ M : ModuleCat.{u} H, P M → Q ((ModuleCat.restrictScalars (f : S →+* H)).obj M))
  [P.IsMonoidal] [Q.IsMonoidal]

/-- **The tensor identity for the derived functors of coinduction**: `V ⊗ Rⁿ N ≅ Rⁿ (V ⊗ N)`,
naturally in `N`, where `R` is the coinduction from `Q` to `P` and `V` is a module in `P` with a
right dual in `P`. -/
def hopfCoinductionRightDerivedTensorIdentityIso (V V' : P.FullSubcategory) [ExactPairing V V']
    (n : ℕ) :
    (hopfCoinduction f P Q).rightDerived n ⋙ tensorLeft V ≅
      tensorLeft ((hopfRestriction f h).obj V) ⋙ (hopfCoinduction f P Q).rightDerived n :=
  (hopfCoinductionAdjunction f h).rightDerivedTensorIdentityIso V V' n

end RightDerived

end TauCeti
