/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LocalModel.ModuleChain.PeriodicSystem
public import TauCeti.RepresentationTheory.LocallyIsomorphic
import TauCeti.LinearAlgebra.TensorProduct.Rearrange

/-!
# Chains of modules of the type of an EL datum

Let `(B, V, O_B, 𝓛)` be an EL datum over `O`. The lattices of `𝓛` form a periodic system of modules
over `O`, with the inclusions as transition maps and multiplication by `b` as periodicity
isomorphisms. Its extension of scalars `Λ ↦ R ⊗ Λ` to an `O`-algebra `R` is the *standard* system
over `R`.

A *chain of modules of type `𝓛`* over `R` is a periodic system `Λ ↦ M_Λ` which locally on `Spec R`
looks like the standard one, in the following sense: `M_Λ` is locally isomorphic to `R ⊗ Λ`, and for
adjacent lattices `Λ' ⊂ Λ` the cokernel of `M_Λ' → M_Λ` is locally isomorphic to `R ⊗ (Λ / Λ')`, in
both cases as modules over `O_B ⊗ R`. The second condition is on the cokernel only: the transition
maps are usually not injective, for example when a uniformizer of `O` vanishes in `R`.

## Main definitions

* `TauCeti.ELDatum.latticeSystem D`: the periodic system over `O` given by the lattices of `D`.
* `TauCeti.ELDatum.standard D R`: the standard system `Λ ↦ R ⊗ Λ`.
* `TauCeti.ELDatum.standardBaseChangeEquiv`: the isomorphism `L ⊗ (R ⊗ Λ) ≃ L ⊗ V` over an extension
  `L` of `K`, if `V` is the scalar extension of `Λ`, for instance if `Λ` is free.
* `TauCeti.ELDatum.PeriodicSystem.IsLocallyStandard`: the local conditions on a periodic system.
* `TauCeti.ELDatum.ModuleChain D R`: chains of modules of type `𝓛` over `R`.
* `TauCeti.ELDatum.ModuleChain.standard`, `TauCeti.ELDatum.ModuleChain.baseChange`: the standard
  chain, and extension of scalars of chains.
* `TauCeti.ELDatum.ModuleChain.isoSetoid D R`: the relation of being isomorphic on chains.

## Main results

* `TauCeti.ELDatum.isLocallyStandard_standard`: the standard system is a chain of modules.
* `TauCeti.ELDatum.PeriodicSystem.IsLocallyStandard.baseChange`: the local conditions are stable
  under extension of scalars.
* `TauCeti.ELDatum.PeriodicSystem.IsLocallyStandard.finite`,
  `TauCeti.ELDatum.PeriodicSystem.IsLocallyStandard.finitePresentation`,
  `TauCeti.ELDatum.PeriodicSystem.IsLocallyStandard.projective`: the modules of a chain are finite,
  and they are finitely presented, or projective, if the lattices are.
* `TauCeti.ELDatum.finrank_standard_obj`: the modules of the standard system over a nontrivial ring
  have rank `dim V` if the lattices are free and `K` is the fraction field of `O`.
* `TauCeti.ELDatum.standardBaseChangeEquiv_map`, `TauCeti.ELDatum.standardBaseChangeEquiv_action`:
  if `V` is the scalar extension of the lattices, then over an extension `L` of `K` the modules of
  the standard system become `L ⊗ V`, its structure maps multiplication by elements of `B`, and the
  action of `O_B` the one through `B`.

## References

* M. Rapoport and T. Zink, *Period spaces for `p`-divisible groups*, Definition 3.6.
* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Definition 21.6.1.
-/

public section

open TensorProduct

universe u v w w'

namespace TauCeti.ELDatum

variable {O K B V : Type*} [CommRing O] [Field K] [Algebra O K] [Ring B] [Algebra K B]
  [Algebra O B] [IsScalarTower O K B] [AddCommGroup V] [Module O V] [Module K V] [Module B V]
  [IsScalarTower O K V] [IsScalarTower O B V] (D : ELDatum O K B V)

section LatticeSystem

/-- The periodic system over `O` formed by the lattices `Λ` of an EL datum. The map `Λ → Λ'` lying
over `b` is multiplication by `b`, so the transition maps are the inclusions. -/
@[expose]
def latticeSystem : D.PeriodicSystem O where
  obj Λ := Λ.toSubmodule
  -- A restricted map is computed in `V`, so every equation below is one about scalar multiples of a
  -- vector `v` of `V` by elements of `B`.
  action Λ :=
    { toFun a := (Algebra.lsmul O O V (a : B)).restrict fun _ ↦ Λ.smul_mem a.property
      map_one' := LinearMap.ext fun v ↦ Subtype.ext <| one_smul B (v : V)
      map_mul' a a' := LinearMap.ext fun v ↦ Subtype.ext <| mul_smul (a : B) (a' : B) (v : V)
      map_zero' := LinearMap.ext fun v ↦ Subtype.ext <| zero_smul B (v : V)
      map_add' a a' := LinearMap.ext fun v ↦ Subtype.ext <| add_smul (a : B) (a' : B) (v : V) }
  action_algebraMap _ c v := Subtype.ext <| algebraMap_smul B c (v : V)
  map b _ _ h := (Algebra.lsmul O O V ((b : Bˣ) : B)).restrict (Lattice.smul_le_iff.1 h)
  map_action b _ _ _ a v := Subtype.ext <|
    show ((b : Bˣ) : B) • (a : B) • (v : V) =
        (D.order.conjAut b a : B) • ((b : Bˣ) : B) • (v : V) by
      simp [smul_smul, mul_assoc]
  map_map b c _ _ _ _ _ _ v := Subtype.ext <| (mul_smul ((c : Bˣ) : B) ((b : Bˣ) : B) (v : V)).symm
  map_eq_action b a hab _ _ v := Subtype.ext <| congrArg (· • (v : V)) hab

-- The module of `D.latticeSystem` at `Λ` is `Λ.toSubmodule` by definition.
instance (Λ : D.Lattice) : Module.Finite O (D.latticeSystem.obj Λ) :=
  inferInstanceAs (Module.Finite O Λ.toSubmodule)

instance (Λ : D.Lattice) [Module.FinitePresentation O Λ.toSubmodule] :
    Module.FinitePresentation O (D.latticeSystem.obj Λ) :=
  inferInstanceAs (Module.FinitePresentation O Λ.toSubmodule)

instance (Λ : D.Lattice) [Module.Projective O Λ.toSubmodule] :
    Module.Projective O (D.latticeSystem.obj Λ) :=
  inferInstanceAs (Module.Projective O Λ.toSubmodule)

/-- The lattices of an EL datum are finitely generated over `O`. The modules `R ⊗ Λ` of the standard
system are then finitely generated over `R`, by `PeriodicSystem.finite_baseChange_obj`. -/
instance finite_latticeSystem_obj (Λ : D.Lattice) : Module.Finite O (D.latticeSystem.obj Λ) :=
  -- The module of `D.latticeSystem` at `Λ` is `Λ.toSubmodule` by definition.
  Submodule.IsLattice.finite K Λ.toSubmodule

@[simp]
theorem coe_latticeSystem_action (Λ : D.Lattice) (a : D.order) (v : Λ.toSubmodule) :
    (D.latticeSystem.action Λ a v : Λ.toSubmodule).val = (a : B) • (v : V) :=
  rfl

@[simp]
theorem coe_latticeSystem_map (b : D.normalizer) {Λ Λ' : D.Lattice} (h : b • Λ ≤ Λ')
    (v : Λ.toSubmodule) :
    (D.latticeSystem.map b h v : Λ'.toSubmodule).val = ((b : Bˣ) : B) • (v : V) :=
  rfl

/-- The transition maps between the lattices of an EL datum are the inclusions. -/
@[simp]
theorem latticeSystem_transition {Λ Λ' : D.Lattice} (h : Λ ≤ Λ') (v : Λ.toSubmodule) :
    D.latticeSystem.transition h v =
      Submodule.inclusion (Lattice.toSubmodule_le_toSubmodule.2 h) v :=
  (D.latticeSystem.transition_apply h v).trans <| Subtype.ext <| by
    rw [coe_latticeSystem_map]
    simp

/-- The periodicity isomorphism `Λ ≃ b Λ` of the lattices of an EL datum is multiplication by
`b`. -/
@[simp]
theorem coe_latticeSystem_periodicity (b : D.normalizer) (Λ : D.Lattice) (v : Λ.toSubmodule) :
    (D.latticeSystem.periodicity b Λ v : (b • Λ).toSubmodule).val = ((b : Bˣ) : B) • (v : V) :=
  (congrArg Subtype.val (D.latticeSystem.periodicity_apply b Λ v)).trans
    (D.coe_latticeSystem_map b le_rfl v)

/-- The range of the transition map between two lattices `Λ' ⊆ Λ` is `Λ'`, viewed as a submodule of
`Λ`. Hence its cokernel is `Λ / Λ'`. -/
theorem range_latticeSystem_transition {Λ' Λ : D.Lattice} (h : Λ' ≤ Λ) :
    (D.latticeSystem.transition h).range.toSubmodule =
      Λ'.toSubmodule.submoduleOf Λ.toSubmodule := by
  have hi : (D.latticeSystem.transition h).toLinearMap =
      Submodule.inclusion (Lattice.toSubmodule_le_toSubmodule.2 h) :=
    LinearMap.ext (D.latticeSystem_transition h)
  rw [Representation.IntertwiningMap.range_toSubmodule, hi, Submodule.submoduleOf]
  exact Submodule.range_inclusion _ _ _

/-- The standard periodic system `Λ ↦ R ⊗ Λ` over an `O`-algebra `R`. -/
noncomputable abbrev standard (R : Type u) [CommRing R] [Algebra O R] : D.PeriodicSystem R :=
  D.latticeSystem.baseChange R

/-- If `K` is the fraction field of `O` and the lattice `Λ` is free, for instance if `O` is a
discrete valuation ring, the module `R ⊗ Λ` of the standard system over a nontrivial ring `R` has
rank `dim V`. -/
theorem finrank_standard_obj [IsFractionRing O K] (R : Type u) [CommRing R] [Nontrivial R]
    [Algebra O R] (Λ : D.Lattice) [Module.Free O Λ.toSubmodule] :
    Module.finrank R ((D.standard R).obj Λ) = Module.finrank K V :=
  have := IsDomain.of_faithfulSMul O K
  -- The module `(D.standard R).obj Λ` is `R ⊗[O] Λ.toSubmodule` by definition.
  (Module.finrank_baseChange (R := R) (S := O) (M' := Λ.toSubmodule)).trans <|
    Λ.toSubmodule.finrank_eq_finrank K Submodule.IsFullLattice.span_eq_top

end LatticeSystem

section BaseChange

-- In this section the module `(D.standard R).obj Λ` is `R ⊗[O] Λ.toSubmodule` by definition
-- (`PeriodicSystem.baseChange_obj`), so the results on the scalar extension of `Λ.toSubmodule`
-- apply to it.

variable {R L : Type*} [CommRing R] [Algebra O R] [CommRing L] [Algebra O L] [Algebra K L]
  [Algebra R L] [IsScalarTower O K L] [IsScalarTower O R L]

variable (L) in
/-- **The standard system over an extension of `K`.** If `V` is the scalar extension of the lattice
`Λ`, for instance if `Λ` is free (`Submodule.isBaseChange_subtype`), the extension of the module
`R ⊗ Λ` of the standard system over `R` to an `R`-algebra `L` over `K` is `L ⊗ V`. -/
noncomputable def standardBaseChangeEquiv (Λ : D.Lattice)
    (hΛ : IsBaseChange K Λ.toSubmodule.subtype) :
    L ⊗[R] (D.standard R).obj Λ ≃ₗ[L] L ⊗[K] V :=
  hΛ.baseChangeBaseChangeEquiv R L

/-- The isomorphism `L ⊗ (R ⊗ Λ) ≃ L ⊗ V` sends `x ⊗ (r ⊗ v)` to `r x ⊗ v`. -/
@[simp]
theorem standardBaseChangeEquiv_tmul (Λ : D.Lattice)
    (hΛ : IsBaseChange K Λ.toSubmodule.subtype) (x : L) (r : R) (v : Λ.toSubmodule) :
    D.standardBaseChangeEquiv L Λ hΛ (x ⊗ₜ[R] (r ⊗ₜ[O] v : R ⊗[O] Λ.toSubmodule)) =
      (r • x) ⊗ₜ[K] (v : V) :=
  hΛ.baseChangeBaseChangeEquiv_tmul x r v

/-- The inverse of the isomorphism `L ⊗ (R ⊗ Λ) ≃ L ⊗ V` sends `x ⊗ v`, for `v` in `Λ`, to
`x ⊗ (1 ⊗ v)`. -/
@[simp]
theorem standardBaseChangeEquiv_symm_tmul_coe (Λ : D.Lattice)
    (hΛ : IsBaseChange K Λ.toSubmodule.subtype) (x : L) (v : Λ.toSubmodule) :
    (D.standardBaseChangeEquiv (R := R) L Λ hΛ).symm (x ⊗ₜ[K] (v : V)) =
      x ⊗ₜ[R] (1 ⊗ₜ[O] v : R ⊗[O] Λ.toSubmodule) :=
  hΛ.baseChangeBaseChangeEquiv_symm_tmul x v

variable [IsScalarTower K B V]

/-- If `V` is the scalar extension of the lattices `Λ` and `Λ'`, then over an extension of `K` the
map of the standard system from `Λ` to `Λ'` lying over `b` becomes multiplication by `b` on `L ⊗ V`.
In particular it becomes an isomorphism. -/
theorem standardBaseChangeEquiv_map {Λ Λ' : D.Lattice}
    (hΛ : IsBaseChange K Λ.toSubmodule.subtype) (hΛ' : IsBaseChange K Λ'.toSubmodule.subtype)
    (b : D.normalizer) (h : b • Λ ≤ Λ') (x : L ⊗[R] (D.standard R).obj Λ) :
    D.standardBaseChangeEquiv L Λ' hΛ' (((D.standard R).map b h).baseChange L x) =
      (Algebra.lsmul K K V ((b : Bˣ) : B)).baseChange L (D.standardBaseChangeEquiv L Λ hΛ x) := by
  rw [PeriodicSystem.baseChange_map]
  exact hΛ.baseChangeBaseChangeEquiv_baseChange hΛ' (D.latticeSystem.map b h)
    (Algebra.lsmul K K V ((b : Bˣ) : B)) (D.coe_latticeSystem_map b h) x

/-- If `V` is the scalar extension of the lattice `Λ`, then over an extension of `K` the action of
`O_B` on the module `R ⊗ Λ` of the standard system becomes its action on `L ⊗ V` through `B`. -/
theorem standardBaseChangeEquiv_action {Λ : D.Lattice}
    (hΛ : IsBaseChange K Λ.toSubmodule.subtype) (a : D.order)
    (x : L ⊗[R] (D.standard R).obj Λ) :
    D.standardBaseChangeEquiv L Λ hΛ (((D.standard R).action Λ a).baseChange L x) =
      (Algebra.lsmul K K V (a : B)).baseChange L (D.standardBaseChangeEquiv L Λ hΛ x) := by
  rw [PeriodicSystem.baseChange_action]
  exact hΛ.baseChangeBaseChangeEquiv_baseChange hΛ (D.latticeSystem.action Λ a)
    (Algebra.lsmul K K V (a : B)) (D.coe_latticeSystem_action Λ a) x

end BaseChange

namespace PeriodicSystem

variable {D} {R : Type u} [CommRing R] [Algebra O R]

/-- The local conditions on a periodic system of modules over `R` which define the chains of modules
of type `𝓛`. Locally on `Spec R`, the module `M_Λ` is isomorphic to `R ⊗ Λ`, and for adjacent
lattices `Λ' ⊂ Λ` the cokernel of `M_Λ' → M_Λ` is isomorphic to `R ⊗ (Λ / Λ')`. All the isomorphisms
are linear over `O_B`. -/
structure IsLocallyStandard (P : D.PeriodicSystem R) : Prop where
  /-- The module `M_Λ` is locally isomorphic to `R ⊗ Λ`. -/
  isLocallyIsomorphic_rep : ∀ Λ,
    (P.rep Λ).IsLocallyIsomorphic ((D.latticeSystem.rep Λ).baseChange R)
  /-- The cokernel of `M_Λ' → M_Λ` for adjacent `Λ' ⊂ Λ` is locally isomorphic to
  `R ⊗ (Λ / Λ')`. -/
  isLocallyIsomorphic_quotient : ∀ {Λ' Λ : D.Lattice} (h : Λ' ⋖ Λ),
    (P.quotient h.le).IsLocallyIsomorphic ((D.latticeSystem.quotient h.le).baseChange R)

namespace IsLocallyStandard

/-- The modules of a chain are finite. -/
theorem finite {P : PeriodicSystem.{u, w} D R} (hP : P.IsLocallyStandard) (Λ : D.Lattice) :
    Module.Finite R (P.obj Λ) :=
  (hP.isLocallyIsomorphic_rep Λ).finite

/-- The modules of a chain are finitely presented if the lattices are. -/
theorem finitePresentation {P : PeriodicSystem.{u, w} D R} (hP : P.IsLocallyStandard)
    (Λ : D.Lattice) [Module.FinitePresentation O Λ.toSubmodule] :
    Module.FinitePresentation R (P.obj Λ) :=
  (hP.isLocallyIsomorphic_rep Λ).finitePresentation

/-- The modules of a chain are projective if the lattices are projective. -/
theorem projective {P : PeriodicSystem.{u, w} D R} (hP : P.IsLocallyStandard)
    (Λ : D.Lattice) [Module.Projective O Λ.toSubmodule] : Module.Projective R (P.obj Λ) :=
  (hP.isLocallyIsomorphic_rep Λ).projective

/-- The local conditions for a chain of modules are invariant under isomorphism. -/
theorem of_iso {P : PeriodicSystem.{u, w} D R} {Q : PeriodicSystem.{u, w'} D R}
    (hP : P.IsLocallyStandard) (e : P.Iso Q) : Q.IsLocallyStandard where
  isLocallyIsomorphic_rep Λ :=
    (Representation.IsLocallyIsomorphic.of_equiv (e.equiv Λ).symm).trans
      (hP.isLocallyIsomorphic_rep Λ)
  isLocallyIsomorphic_quotient h :=
    (Representation.IsLocallyIsomorphic.of_equiv (e.quotientEquiv h.le).symm).trans
      (hP.isLocallyIsomorphic_quotient h)

/-- The local conditions for a chain of modules are stable under extension of scalars. -/
theorem baseChange {P : PeriodicSystem.{u, w} D R} (hP : P.IsLocallyStandard) (S : Type v)
    [CommRing S] [Algebra O S] [Algebra R S] [IsScalarTower O R S] :
    (P.baseChange S).IsLocallyStandard where
  -- The representation `(P.baseChange S).rep Λ` is `(P.rep Λ).baseChange S` by definition
  -- (`baseChange_rep`), and in the same way for the system of lattices.
  isLocallyIsomorphic_rep Λ :=
    ((hP.isLocallyIsomorphic_rep Λ).baseChange S).trans
      (.of_equiv (Representation.baseChangeTowerEquiv _))
  isLocallyIsomorphic_quotient h :=
    (Representation.IsLocallyIsomorphic.of_equiv (P.quotientBaseChangeEquiv S h.le)).trans <|
      ((hP.isLocallyIsomorphic_quotient h).baseChange S).trans
        (.of_equiv (Representation.baseChangeTowerEquiv _))

end IsLocallyStandard

end PeriodicSystem

/-- The standard system `Λ ↦ R ⊗ Λ` satisfies the local conditions for a chain of modules. -/
theorem isLocallyStandard_standard (R : Type u) [CommRing R] [Algebra O R] :
    (D.standard R).IsLocallyStandard where
  -- The two representations agree by definition (`PeriodicSystem.baseChange_rep`).
  isLocallyIsomorphic_rep _ := .refl _
  isLocallyIsomorphic_quotient h := .of_equiv (D.latticeSystem.quotientBaseChangeEquiv R h.le)

/-- A *chain of modules of type `𝓛`* over an `O`-algebra `R`, for an EL datum `(B, V, O_B, 𝓛)`: a
periodic system `Λ ↦ M_Λ` of modules over `R` such that, locally on `Spec R` and linearly over
`O_B`, the module `M_Λ` is isomorphic to `R ⊗ Λ` and the cokernel of `M_Λ' → M_Λ` for adjacent
`Λ' ⊂ Λ` is isomorphic to `R ⊗ (Λ / Λ')`. -/
structure ModuleChain (R : Type u) [CommRing R] [Algebra O R] extends
    PeriodicSystem.{u, w} D R where
  /-- The modules and the cokernels of the chain are locally the standard ones. -/
  isLocallyStandard : toPeriodicSystem.IsLocallyStandard

namespace ModuleChain

/-- The standard chain of modules `Λ ↦ R ⊗ Λ`. -/
@[expose, simps toPeriodicSystem]
noncomputable def standard (R : Type u) [CommRing R] [Algebra O R] : D.ModuleChain R where
  toPeriodicSystem := D.standard R
  isLocallyStandard := D.isLocallyStandard_standard R

variable {D} {R : Type u} [CommRing R] [Algebra O R]

instance (M : ModuleChain.{u, w} D R) (Λ : D.Lattice) [Module.Projective O Λ.toSubmodule] :
    Module.Projective R (M.obj Λ) :=
  M.isLocallyStandard.projective Λ

instance (M : ModuleChain.{u, w} D R) (Λ : D.Lattice) : Module.Finite R (M.obj Λ) :=
  M.isLocallyStandard.finite Λ

instance (M : ModuleChain.{u, w} D R) (Λ : D.Lattice) [Module.FinitePresentation O Λ.toSubmodule] :
    Module.FinitePresentation R (M.obj Λ) :=
  M.isLocallyStandard.finitePresentation Λ

/-- The extension of scalars `Λ ↦ S ⊗ M_Λ` of a chain of modules along a map `R → S` of
`O`-algebras. -/
@[expose, simps toPeriodicSystem]
noncomputable def baseChange (M : ModuleChain.{u, w} D R) (S : Type v) [CommRing S] [Algebra O S]
    [Algebra R S] [IsScalarTower O R S] : D.ModuleChain S where
  toPeriodicSystem := M.toPeriodicSystem.baseChange S
  isLocallyStandard := M.isLocallyStandard.baseChange S

variable (D R) in
/-- The extension of scalars of the standard chain over `R` along `R → S` is the standard chain over
`S`. -/
noncomputable def standardBaseChangeIso (S : Type v) [CommRing S] [Algebra O S] [Algebra R S]
    [IsScalarTower O R S] :
    ((standard D R).baseChange S).toPeriodicSystem.Iso (standard D S).toPeriodicSystem :=
  D.latticeSystem.baseChangeTowerIso R S

/-- The comparison of standard chains is the isomorphism `S ⊗ (R ⊗ Λ) ≃ S ⊗ Λ` for the tower
`O → R → S`. -/
@[simp]
theorem standardBaseChangeIso_equiv (S : Type v) [CommRing S] [Algebra O S] [Algebra R S]
    [IsScalarTower O R S] (Λ : D.Lattice) :
    (standardBaseChangeIso D R S).equiv Λ =
      (D.latticeSystem.baseChangeTowerIso R S).equiv Λ :=
  (rfl)

variable (D R) in
/-- The relation of being isomorphic on chains of modules over `R`. -/
def isoSetoid : Setoid (ModuleChain.{u, w} D R) where
  r M M' := Nonempty (M.toPeriodicSystem.Iso M'.toPeriodicSystem)
  iseqv := ⟨fun _ ↦ ⟨.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ ↦ ⟨e.trans e'⟩⟩

/-- Two chains of modules are related by `isoSetoid` exactly when they are isomorphic. -/
@[simp]
theorem isoSetoid_r {M M' : ModuleChain.{u, w} D R} :
    (isoSetoid D R).r M M' ↔ Nonempty (M.toPeriodicSystem.Iso M'.toPeriodicSystem) :=
  Iff.rfl

end ModuleChain

end TauCeti.ELDatum
