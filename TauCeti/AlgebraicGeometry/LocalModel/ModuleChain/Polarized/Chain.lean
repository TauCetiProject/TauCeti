/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Chain
public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.Polarized.Polarization

/-!
# Polarized chains of modules

Let `𝓛` be the set of lattices of a PEL datum over `O`, and assume that `K` is the fraction field
of `O` and that the lattices are projective, for instance that `O` is a discrete valuation ring. A
*polarized chain of modules* over an `O`-algebra `R` is a chain `Λ ↦ M_Λ` of modules of type `𝓛`
with an invertible `R`-module `L` and a polarization with values in `L`. The line `L` belongs to the
data. An isomorphism of polarized chains includes an isomorphism of the lines, which is the
similitude factor, so the automorphisms of the standard polarized chain are a group of similitudes
and not of isometries.

The form of the datum restricts to perfect pairings `Λ × Λ* → O`. They are a polarization of the
system of lattices, and their extension of scalars is the polarization of the standard chain
`Λ ↦ R ⊗ Λ`.

## Main definitions

* `TauCeti.PELDatum.latticePairing`, `TauCeti.PELDatum.latticePolarization`: the pairings
  `Λ × Λ* → O` and the polarization that they form.
* `TauCeti.PELDatum.PolarizedModuleChain D R`: polarized chains of modules over `R`.
* `TauCeti.PELDatum.PolarizedModuleChain.Iso`: isomorphisms of polarized chains. The automorphisms
  of a polarized chain form a group.
* `TauCeti.PELDatum.PolarizedModuleChain.congrLine`: replacing the line by an isomorphic one.
* `TauCeti.PELDatum.PolarizedModuleChain.baseChange`: extension of scalars.
* `TauCeti.PELDatum.PolarizedModuleChain.standard`: the standard polarized chain.

## Main results

* `TauCeti.PELDatum.bijective_latticePairing`: if `K` is the fraction field of `O`, the pairing
  `Λ × Λ* → O` identifies a reflexive lattice `Λ` with the dual of `Λ*`.
* `TauCeti.PELDatum.PolarizedModuleChain.congrLineIso`: changing the line, for instance changing the
  trivialization of a trivial line, does not change the isomorphism class.
* `TauCeti.PELDatum.PolarizedModuleChain.baseChangeSelfIso`: extension of scalars along the
  identity.
* `TauCeti.PELDatum.PolarizedModuleChain.baseChangeTowerIso`: extension of scalars in two steps.
* `TauCeti.PELDatum.PolarizedModuleChain.standardBaseChangeIso`: the standard polarized chain is
  stable under extension of scalars.

## References

* M. Rapoport and T. Zink, *Period spaces for `p`-divisible groups*, Chapter 3.
* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Definition 21.6.2.
-/

public section

open TensorProduct

universe u v w w' w'' w''' x x' x'' x'''

namespace TauCeti.PELDatum

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [StarRing B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] (D : PELDatum O K B V)

section LatticePolarization

/-- The pairing `Λ × Λ* → O` given by the form of a PEL datum. -/
noncomputable def latticePairing [FaithfulSMul O K] (Λ : D.Lattice) :
    Λ.toSubmodule →ₗ[O] (D.dual Λ).toSubmodule →ₗ[O] O :=
  have := IsDomain.of_faithfulSMul O K
  D.form.dualSubmoduleToDual (D.dual Λ).toSubmodule ∘ₗ
    Submodule.inclusion ((ELDatum.Lattice.toSubmodule_le_toSubmodule.2 (D.le_dual_dual Λ)).trans_eq
      (D.toSubmodule_dual _))

@[simp]
theorem algebraMap_latticePairing [FaithfulSMul O K] (Λ : D.Lattice) (v : Λ.toSubmodule)
    (w : (D.dual Λ).toSubmodule) : algebraMap O K (D.latticePairing Λ v w) = D.form v w := by
  rw [latticePairing, LinearMap.comp_apply, LinearMap.BilinForm.dualSubmoduleToDual_apply_apply,
    LinearMap.BilinForm.dualSubmodulePairing_spec, Submodule.coe_inclusion]

variable [IsFractionRing O K]

/-- If `K` is the fraction field of `O`, the pairing `Λ × Λ* → O` identifies a reflexive lattice `Λ`
with the dual module of `Λ*`. -/
theorem bijective_latticePairing (Λ : D.Lattice) [Module.IsReflexive O Λ.toSubmodule] :
    Function.Bijective (D.latticePairing Λ) := by
  have := IsDomain.of_faithfulSMul O K
  have h : Λ.toSubmodule = D.form.dualSubmodule (D.dual Λ).toSubmodule := by
    rw [← toSubmodule_dual, dual_dual]
  have key : D.latticePairing Λ =
      (D.form.dualSubmoduleEquivDual D.nondegenerate (D.dual Λ).toSubmodule).toLinearMap ∘ₗ
        (LinearEquiv.ofEq _ _ h).toLinearMap := by
    ext v w
    exact IsFractionRing.injective O K <| by simp
  rw [key, LinearMap.coe_comp]
  exact (LinearEquiv.bijective _).comp (LinearEquiv.bijective _)

variable [∀ Λ : D.Lattice, Module.IsReflexive O Λ.toSubmodule]

/-- If `K` is the fraction field of `O` and the lattices are reflexive, the polarization of the
system of lattices of a PEL datum given by the form `Λ × Λ* → O`, `(v, w) ↦ (v, w)`. -/
@[expose, simps -isSimp]
noncomputable def latticePolarization : D.Polarization D.latticeSystem O where
  pairing Λ := D.latticePairing Λ
  bijective_pairing Λ := D.bijective_latticePairing Λ
  -- The equations are checked in `K`, where the values of the pairing are those of the form. The
  -- modules of `D.latticeSystem` are the lattices by definition, and its maps are computed in `V`.
  pairing_action Λ a m n := IsFractionRing.injective O K <|
    (D.algebraMap_latticePairing Λ _ _).trans <| (D.form_smul_left a _ _).trans
      (D.algebraMap_latticePairing Λ m (D.latticeSystem.action (D.dual Λ) (star a) n)).symm
  pairing_map b Λ Λ' h m n := IsFractionRing.injective O K <|
    (D.algebraMap_latticePairing Λ' _ _).trans <| (D.form_smul_left (b : Bˣ) _ _).trans
      (D.algebraMap_latticePairing Λ m
        (D.latticeSystem.map (star b) (D.star_smul_dual_le h) n)).symm
  pairing_dual_transition_eq_neg Λ m n := by
    apply IsFractionRing.injective O K
    rw [map_neg]
    refine (D.algebraMap_latticePairing (D.dual Λ) n _).trans <| .trans ?_
      (congrArg Neg.neg (D.algebraMap_latticePairing Λ m n)).symm
    rw [D.isAlt.neg_eq]
    exact congrArg (fun v : (D.dual (D.dual Λ)).toSubmodule ↦
      D.form ((D.dual Λ).toSubmodule.subtype n) v) (D.latticeSystem_transition (D.le_dual_dual Λ) m)

/-- The pairings of the polarization of the system of lattices take the values of the form. -/
@[simp]
theorem algebraMap_latticePolarization_pairing (Λ : D.Lattice) (v : Λ.toSubmodule)
    (w : (D.dual Λ).toSubmodule) :
    algebraMap O K (D.latticePolarization.pairing Λ v w) = D.form v w :=
  -- The modules of `D.latticeSystem` are the lattices by definition.
  D.algebraMap_latticePairing Λ v w

end LatticePolarization

/-- A *polarized chain of modules* over an `O`-algebra `R`, for a PEL datum: a chain `Λ ↦ M_Λ` of
modules of type `𝓛` with an invertible `R`-module `L` and a polarization with values in `L`, that is
antisymmetric isomorphisms `M_Λ ≃ Hom_R(M_{Λ*}, L)` compatible with the action of `O_B`, the
transition maps and the periodicity isomorphisms. The line `L` is part of the data and is not
trivialized. -/
structure PolarizedModuleChain (R : Type u) [CommRing R] [Algebra O R] extends
    ELDatum.ModuleChain.{u, w} D.toELDatum R where
  /-- The line `L` in which the polarization takes values. -/
  line : Type x
  [addCommGroupLine : AddCommGroup line]
  [moduleLine : Module R line]
  /-- The module `L` is invertible. -/
  [invertible_line : Module.Invertible R line]
  /-- The polarization with values in `L`. -/
  polarization : D.Polarization toPeriodicSystem line

namespace PolarizedModuleChain

attribute [instance] addCommGroupLine moduleLine invertible_line

variable {D} {R : Type u} [CommRing R] [Algebra O R]

/-- An isomorphism of polarized chains of modules: an isomorphism of the chains and an isomorphism
of the lines which carry one polarization to the other. The isomorphism of the lines is the
similitude factor. -/
@[ext]
structure Iso (M : PolarizedModuleChain.{u, w, x} D R)
    (N : PolarizedModuleChain.{u, w', x'} D R) extends
    ELDatum.PeriodicSystem.Iso M.toPeriodicSystem N.toPeriodicSystem where
  /-- The isomorphism of the lines. -/
  lineEquiv : M.line ≃ₗ[R] N.line
  /-- The isomorphisms carry one polarization to the other. -/
  pairing_equiv : ∀ Λ (m : M.obj Λ) (n : M.obj (D.dual Λ)),
    N.polarization.pairing Λ (equiv Λ m) (equiv (D.dual Λ) n) =
      lineEquiv (M.polarization.pairing Λ m n)

namespace Iso

attribute [simp] pairing_equiv

variable {M : PolarizedModuleChain.{u, w, x} D R} {N : PolarizedModuleChain.{u, w', x'} D R}
  {T : PolarizedModuleChain.{u, w'', x''} D R}

/-- The identity isomorphism of a polarized chain. -/
@[expose, simps toIso lineEquiv]
def refl (M : PolarizedModuleChain.{u, w, x} D R) : M.Iso M where
  toIso := .refl _
  lineEquiv := .refl R _
  pairing_equiv Λ m n := by simp

/-- The inverse of an isomorphism of polarized chains. -/
@[expose, simps toIso lineEquiv]
def symm (e : M.Iso N) : N.Iso M where
  toIso := e.toIso.symm
  lineEquiv := e.lineEquiv.symm
  pairing_equiv Λ m n := by
    rw [LinearEquiv.eq_symm_apply, ← e.pairing_equiv]
    simp

/-- The composite of two isomorphisms of polarized chains. -/
@[expose, simps toIso lineEquiv]
def trans (e : M.Iso N) (e' : N.Iso T) : M.Iso T where
  toIso := e.toIso.trans e'.toIso
  lineEquiv := e.lineEquiv.trans e'.lineEquiv
  pairing_equiv Λ m n := by simp

/-- An isomorphism of polarized chains is determined by its isomorphism of chains and its
isomorphism of lines. -/
theorem ext_toIso {e e' : M.Iso N} (h : e.toIso = e'.toIso) (hl : e.lineEquiv = e'.lineEquiv) :
    e = e' :=
  Iso.ext (congrArg ELDatum.PeriodicSystem.Iso.equiv h) hl

@[simp]
theorem symm_symm (e : M.Iso N) : e.symm.symm = e :=
  rfl

@[simp]
theorem refl_symm : (refl M).symm = refl M :=
  rfl

@[simp]
theorem refl_trans (e : M.Iso N) : (refl M).trans e = e :=
  rfl

@[simp]
theorem trans_refl (e : M.Iso N) : e.trans (refl N) = e :=
  rfl

/-- Composition of isomorphisms of polarized chains is associative. -/
@[simp]
theorem trans_assoc {U : PolarizedModuleChain.{u, w''', x'''} D R} (e : M.Iso N) (e' : N.Iso T)
    (e'' : T.Iso U) : (e.trans e').trans e'' = e.trans (e'.trans e'') :=
  rfl

@[simp]
theorem symm_trans (e : M.Iso N) (e' : N.Iso T) : (e.trans e').symm = e'.symm.trans e.symm :=
  rfl

@[simp]
theorem self_trans_symm (e : M.Iso N) : e.trans e.symm = refl M :=
  Iso.ext (congrArg _ (e.toIso.self_trans_symm)) e.lineEquiv.self_trans_symm

@[simp]
theorem symm_trans_self (e : M.Iso N) : e.symm.trans e = refl N :=
  Iso.ext (congrArg _ (e.toIso.symm_trans_self)) e.lineEquiv.symm_trans_self

@[simp]
theorem self_trans_symm_assoc (e : M.Iso N) (e' : M.Iso T) : e.trans (e.symm.trans e') = e' := by
  rw [← trans_assoc, self_trans_symm, refl_trans]

@[simp]
theorem symm_trans_self_assoc (e : M.Iso N) (e' : N.Iso T) : e.symm.trans (e.trans e') = e' := by
  rw [← trans_assoc, symm_trans_self, refl_trans]

/-- The automorphisms of a polarized chain form a group, with `(e * e') m = e (e' m)`. -/
instance : Group (M.Iso M) where
  mul e e' := e'.trans e
  one := refl M
  inv := symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel e := Iso.ext (congrArg _ (inv_mul_cancel e.toIso)) (inv_mul_cancel e.lineEquiv)

@[simp]
theorem toIso_one : (1 : M.Iso M).toIso = 1 :=
  (rfl)

@[simp]
theorem toIso_mul (e e' : M.Iso M) : (e * e').toIso = e.toIso * e'.toIso :=
  (rfl)

@[simp]
theorem toIso_inv (e : M.Iso M) : e⁻¹.toIso = e.toIso⁻¹ :=
  (rfl)

@[simp]
theorem lineEquiv_one : (1 : M.Iso M).lineEquiv = 1 :=
  (rfl)

@[simp]
theorem lineEquiv_mul (e e' : M.Iso M) : (e * e').lineEquiv = e.lineEquiv * e'.lineEquiv :=
  (rfl)

@[simp]
theorem lineEquiv_inv (e : M.Iso M) : e⁻¹.lineEquiv = e.lineEquiv⁻¹ :=
  (rfl)

theorem mul_def (e e' : M.Iso M) : e * e' = e'.trans e :=
  (rfl)

theorem one_def : (1 : M.Iso M) = refl M :=
  (rfl)

theorem inv_def (e : M.Iso M) : e⁻¹ = e.symm :=
  (rfl)

/-- An isomorphism `e : M ≃ N` of polarized chains identifies their groups of automorphisms, by
`f ↦ e ∘ f ∘ e⁻¹`. -/
def autCongr (e : M.Iso N) : M.Iso M ≃* N.Iso N where
  toFun f := e.symm.trans (f.trans e)
  invFun f := e.trans (f.trans e.symm)
  left_inv f := by simp
  right_inv f := by simp
  map_mul' f f' := by simp [mul_def]

@[simp]
theorem autCongr_apply (e : M.Iso N) (f : M.Iso M) : e.autCongr f = e.symm.trans (f.trans e) :=
  (rfl)

@[simp]
theorem autCongr_refl : (refl M).autCongr = .refl (M.Iso M) :=
  MulEquiv.ext fun f ↦ by simp

@[simp]
theorem autCongr_symm (e : M.Iso N) : e.autCongr.symm = e.symm.autCongr :=
  MulEquiv.ext fun f ↦ e.autCongr.injective <| by simp

@[simp]
theorem autCongr_trans (e : M.Iso N) (e' : N.Iso T) :
    e.autCongr.trans e'.autCongr = (e.trans e').autCongr :=
  MulEquiv.ext fun f ↦ by simp

/-- On the modules, `e.autCongr f` is the automorphism given by the isomorphism of chains of `e`. -/
theorem toIso_autCongr (e : M.Iso N) (f : M.Iso M) :
    (e.autCongr f).toIso = e.toIso.autCongr f.toIso := by
  simp

end Iso

/-- Replacing the line `L` of a polarized chain by an isomorphic line `L'`. -/
@[expose, simps toModuleChain line polarization]
def congrLine (M : PolarizedModuleChain.{u, w, x} D R) {L' : Type x'} [AddCommGroup L']
    [Module R L'] (e : M.line ≃ₗ[R] L') : PolarizedModuleChain.{u, w, x'} D R where
  toModuleChain := M.toModuleChain
  line := L'
  invertible_line := .congr e
  polarization := M.polarization.congrLine e

/-- Changing the line does not change the isomorphism class of a polarized chain. In particular a
change of trivialization of a trivial line, by a unit of `R`, gives an isomorphic polarized chain,
by an isomorphism which is the identity on the modules. -/
@[expose, simps toIso lineEquiv]
def congrLineIso (M : PolarizedModuleChain.{u, w, x} D R) {L' : Type x'} [AddCommGroup L']
    [Module R L'] (e : M.line ≃ₗ[R] L') : M.Iso (M.congrLine e) where
  toIso := .refl _
  lineEquiv := e
  -- The chain of `M.congrLine e` is that of `M` by definition, and the isomorphism is the identity.
  pairing_equiv _ _ _ := rfl

section BaseChange

variable [∀ Λ : D.Lattice, Module.Projective O Λ.toSubmodule]

/-- The extension of scalars `Λ ↦ S ⊗ M_Λ` of a polarized chain of modules along a map `R → S` of
`O`-algebras. The polarization takes values in `S ⊗ L`. -/
@[expose, simps toModuleChain line, simps -isSimp polarization]
noncomputable def baseChange (M : PolarizedModuleChain.{u, w, x} D R) (S : Type v) [CommRing S]
    [Algebra O S] [Algebra R S] [IsScalarTower O R S] :
    PolarizedModuleChain.{v, max v w, max v x} D S where
  toModuleChain := M.toModuleChain.baseChange S
  line := S ⊗[R] M.line
  polarization := M.polarization.baseChange S

/-- The polarization of an extended chain on pure tensors. -/
@[simp]
theorem baseChange_pairing_tmul_tmul (M : PolarizedModuleChain.{u, w, x} D R) (S : Type v)
    [CommRing S] [Algebra O S] [Algebra R S] [IsScalarTower O R S] (Λ : D.Lattice) (a b : S)
    (m : M.obj Λ) (n : M.obj (D.dual Λ)) :
    (M.baseChange S).polarization.pairing Λ (a ⊗ₜ[R] m) (b ⊗ₜ[R] n) =
      (a * b) ⊗ₜ[R] M.polarization.pairing Λ m n :=
  M.polarization.baseChange_pairing_tmul_tmul S Λ a b m n

/-- Isomorphisms of polarized chains extend along maps of base rings. -/
@[expose, simps toIso lineEquiv]
noncomputable def Iso.baseChange {M : PolarizedModuleChain.{u, w, x} D R}
    {N : PolarizedModuleChain.{u, w', x'} D R} (e : M.Iso N) (S : Type v) [CommRing S]
    [Algebra O S] [Algebra R S] [IsScalarTower O R S] : (M.baseChange S).Iso (N.baseChange S) where
  toIso := e.toIso.baseChange S
  lineEquiv := e.lineEquiv.baseChange R S _ _
  -- The modules of the extended chains are `S ⊗[R] M.obj Λ` and `S ⊗[R] N.obj Λ` by definition. The
  -- equation is one of bilinear maps on these tensor products, so it is checked on `1 ⊗ₜ m`.
  pairing_equiv Λ := LinearMap.congr_fun₂
      (f := ((N.polarization.pairing Λ).baseChange₂ S).compl₁₂
        ((e.equiv Λ).baseChange S).toLinearMap ((e.equiv (D.dual Λ)).baseChange S).toLinearMap)
      (g := ((M.polarization.pairing Λ).baseChange₂ S).compr₂
        (e.lineEquiv.baseChange R S _ _).toLinearMap) <| by
    ext m n
    simp

@[simp]
theorem Iso.baseChange_refl (M : PolarizedModuleChain.{u, w, x} D R) (S : Type v) [CommRing S]
    [Algebra O S] [Algebra R S] [IsScalarTower O R S] :
    (refl M).baseChange S = refl (M.baseChange S) :=
  Iso.ext_toIso (ELDatum.PeriodicSystem.Iso.baseChange_refl (P := M.toPeriodicSystem) S)
    (by
      rw [Iso.baseChange_lineEquiv, refl_lineEquiv, ← LinearEquiv.one_eq_refl,
        LinearEquiv.baseChange_one, LinearEquiv.one_eq_refl, refl_lineEquiv]
      -- the line of the extended chain is `S ⊗[R] M.line` by definition (`baseChange_line`)
      rfl)

@[simp]
theorem Iso.baseChange_trans {M : PolarizedModuleChain.{u, w, x} D R}
    {N : PolarizedModuleChain.{u, w', x'} D R} {T : PolarizedModuleChain.{u, w'', x''} D R}
    (e : M.Iso N) (e' : N.Iso T) (S : Type v) [CommRing S] [Algebra O S] [Algebra R S]
    [IsScalarTower O R S] : (e.trans e').baseChange S = (e.baseChange S).trans (e'.baseChange S) :=
  Iso.ext_toIso (ELDatum.PeriodicSystem.Iso.baseChange_trans S e.toIso e'.toIso)
    -- the lines of the extended chains are `S ⊗[R] _.line` by definition (`baseChange_line`)
    (LinearEquiv.baseChange_trans (A := S) (e := e.lineEquiv) (f := e'.lineEquiv))

@[simp]
theorem Iso.baseChange_symm {M : PolarizedModuleChain.{u, w, x} D R}
    {N : PolarizedModuleChain.{u, w', x'} D R} (e : M.Iso N) (S : Type v) [CommRing S]
    [Algebra O S] [Algebra R S] [IsScalarTower O R S] :
    e.symm.baseChange S = (e.baseChange S).symm :=
  Iso.ext_toIso (ELDatum.PeriodicSystem.Iso.baseChange_symm S e.toIso)
    -- the lines of the extended chains are `S ⊗[R] _.line` by definition (`baseChange_line`)
    (LinearEquiv.baseChange_symm (A := S) (e := e.lineEquiv))

@[simp]
theorem Iso.baseChange_one (M : PolarizedModuleChain.{u, w, x} D R) (S : Type v) [CommRing S]
    [Algebra O S] [Algebra R S] [IsScalarTower O R S] :
    (1 : M.Iso M).baseChange S = 1 := by
  rw [Iso.one_def, Iso.one_def, Iso.baseChange_refl]

@[simp]
theorem Iso.baseChange_mul {M : PolarizedModuleChain.{u, w, x} D R} (e e' : M.Iso M) (S : Type v)
    [CommRing S] [Algebra O S] [Algebra R S] [IsScalarTower O R S] :
    (e * e').baseChange S = e.baseChange S * e'.baseChange S := by
  rw [Iso.mul_def, Iso.mul_def, Iso.baseChange_trans]

@[simp]
theorem Iso.baseChange_inv {M : PolarizedModuleChain.{u, w, x} D R} (e : M.Iso M) (S : Type v)
    [CommRing S] [Algebra O S] [Algebra R S] [IsScalarTower O R S] :
    e⁻¹.baseChange S = (e.baseChange S)⁻¹ := by
  rw [Iso.inv_def, Iso.inv_def, Iso.baseChange_symm]

/-- An isomorphism between extensions of scalars of polarized chains is determined by its values on
the vectors `1 ⊗ m` of the modules and `1 ⊗ l` of the line. -/
@[ext high]
theorem Iso.ext_baseChange {M : PolarizedModuleChain.{u, w, x} D R}
    {N : PolarizedModuleChain.{u, w', x'} D R} {S : Type v} [CommRing S] [Algebra O S]
    [Algebra R S] [IsScalarTower O R S] {e e' : (M.baseChange S).Iso (N.baseChange S)}
    (h : ∀ Λ (m : M.obj Λ),
      e.equiv Λ (M.toBaseChange S Λ m) = e'.equiv Λ (M.toBaseChange S Λ m))
    (hl : ∀ l : M.line, e.lineEquiv (1 ⊗ₜ[R] l) = e'.lineEquiv (1 ⊗ₜ[R] l)) : e = e' := by
  -- the lines of the extended chains are `S ⊗[R] M.line` and `S ⊗[R] N.line` by definition
  have hl' : (e.lineEquiv.toLinearMap : S ⊗[R] M.line →ₗ[S] S ⊗[R] N.line) =
      e'.lineEquiv.toLinearMap :=
    (LinearMap.liftBaseChangeEquiv (M := M.line) (N := S ⊗[R] N.line) S).symm.injective
      (LinearMap.ext hl)
  exact ext_toIso (ELDatum.PeriodicSystem.Iso.ext_baseChange h)
    (LinearEquiv.toLinearMap_injective hl')

/-- Extension of scalars of a polarized chain along the identity of `R` does not change it. -/
@[expose, simps toIso lineEquiv]
noncomputable def baseChangeSelfIso (M : PolarizedModuleChain.{u, w, x} D R) :
    (M.baseChange R).Iso M where
  toIso := M.toPeriodicSystem.baseChangeSelfIso
  lineEquiv := TensorProduct.lid R M.line
  -- As in `Iso.baseChange`, the equation is one of bilinear maps, checked on `1 ⊗ₜ m`.
  pairing_equiv Λ := LinearMap.congr_fun₂
      (f := (M.polarization.pairing Λ).compl₁₂ (Qₗ := R ⊗[R] M.obj Λ)
        (Qₗ' := R ⊗[R] M.obj (D.dual Λ)) (M.toPeriodicSystem.baseChangeSelfIso.equiv Λ).toLinearMap
        (M.toPeriodicSystem.baseChangeSelfIso.equiv (D.dual Λ)).toLinearMap)
      (g := ((M.polarization.pairing Λ).baseChange₂ R).compr₂
        (TensorProduct.lid R M.line).toLinearMap) <| by
    ext m n
    refine (congrArg₂ (fun x y ↦ M.polarization.pairing Λ x y)
      (M.toPeriodicSystem.baseChangeSelfIso_equiv_tmul Λ 1 m)
      (M.toPeriodicSystem.baseChangeSelfIso_equiv_tmul (D.dual Λ) 1 n)).trans ?_
    simp

/-- Extension of scalars of a polarized chain in two steps `R → S → T` is extension of scalars along
the composite. -/
@[expose, simps toIso lineEquiv]
noncomputable def baseChangeTowerIso (M : PolarizedModuleChain.{u, w, x} D R) (S : Type v)
    [CommRing S] [Algebra O S] [Algebra R S] [IsScalarTower O R S] (T : Type*) [CommRing T]
    [Algebra O T] [Algebra R T] [Algebra S T] [IsScalarTower O R T] [IsScalarTower O S T]
    [IsScalarTower R S T] : ((M.baseChange S).baseChange T).Iso (M.baseChange T) where
  toIso := M.toPeriodicSystem.baseChangeTowerIso S T
  lineEquiv := AlgebraTensorModule.cancelBaseChange R S T T M.line
  -- As in `Iso.baseChange`, the modules of the extended chains are tensor products by definition,
  -- so the equations are composed and not rewritten.
  pairing_equiv Λ m n :=
    (congrArg₂ (fun x y ↦ (M.polarization.pairing Λ).baseChange₂ T x y)
      (Representation.baseChangeTowerEquiv_apply (M.rep Λ) m)
      (Representation.baseChangeTowerEquiv_apply (M.rep (D.dual Λ)) n)).trans
    ((M.polarization.pairing Λ).baseChange₂_baseChange₂_apply S (T := T) m n).symm

end BaseChange

section Standard

variable [IsFractionRing O K] [∀ Λ : D.Lattice, Module.Projective O Λ.toSubmodule]

variable (D R) in
/-- The standard polarized chain of modules `Λ ↦ R ⊗ Λ` over an `O`-algebra `R`. The polarization
takes values in `R` and is the extension of scalars of the form `Λ × Λ* → O`. -/
@[expose, simps toModuleChain line, simps -isSimp polarization]
noncomputable def standard : PolarizedModuleChain D R where
  toModuleChain := .standard D.toELDatum R
  line := R
  polarization := (D.latticePolarization.baseChange R).congrLine (AlgebraTensorModule.rid O R R)

/-- The polarization of the standard chain on pure tensors. -/
@[simp]
theorem standard_pairing_tmul_tmul (Λ : D.Lattice) (r s : R) (v : Λ.toSubmodule)
    (w : (D.dual Λ).toSubmodule) :
    (standard D R).polarization.pairing Λ (r ⊗ₜ[O] v) (s ⊗ₜ[O] w) =
      D.latticePairing Λ v w • (r * s) :=
  -- The pairing is the extension of scalars of `D.latticePairing Λ` followed by `R ⊗[O] O ≃ R`. The
  -- tensors lie in the modules of the standard chain by definition only, so nothing is rewritten.
  (congrArg (AlgebraTensorModule.rid O R R)
    (D.latticePolarization.baseChange_pairing_tmul_tmul R Λ r s v w)).trans
    (AlgebraTensorModule.rid_tmul ..)

variable (D R) in
/-- The extension of scalars of the standard polarized chain over `R` along `R → S` is the standard
polarized chain over `S`. -/
@[expose, simps toIso lineEquiv]
noncomputable def standardBaseChangeIso (S : Type v) [CommRing S] [Algebra O S] [Algebra R S]
    [IsScalarTower O R S] : ((standard D R).baseChange S).Iso (standard D S) where
  toIso := D.latticeSystem.baseChangeTowerIso R S
  lineEquiv := AlgebraTensorModule.rid R S S
  -- As in `Iso.baseChange`, the equation is one of bilinear maps, checked on `1 ⊗ₜ (1 ⊗ₜ v)`.
  pairing_equiv Λ := LinearMap.congr_fun₂
      (f := (((D.latticePolarization.pairing Λ).baseChange₂ S).compr₂
        (AlgebraTensorModule.rid O S S).toLinearMap).compl₁₂
          (Representation.baseChangeTowerEquiv (D.latticeSystem.rep Λ)).toLinearMap
          (Representation.baseChangeTowerEquiv (D.latticeSystem.rep (D.dual Λ))).toLinearMap)
      (g := ((((D.latticePolarization.pairing Λ).baseChange₂ R).compr₂
        (AlgebraTensorModule.rid O R R).toLinearMap).baseChange₂ S).compr₂
          (AlgebraTensorModule.rid R S S).toLinearMap) <| by
    ext v w
    simp

end Standard

end PolarizedModuleChain

end TauCeti.PELDatum
