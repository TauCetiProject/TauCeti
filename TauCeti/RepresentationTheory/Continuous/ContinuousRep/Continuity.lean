/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Basic
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Module.GeneralLinearGroup
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Module.ModuleTopology.LinearMap

/-!
# Continuity constructors and discrete comparison for continuous representations

For a finite module `M` carrying its `A`-module topology (`IsModuleTopology A M`), the general
linear-map-family criteria in `TauCeti.Topology.Algebra.Module.ModuleTopology` reduce joint
continuity of an action `Γ × M → M` to pointwise conditions on `Γ`:

* **Orbit continuity** (`IsModuleTopology.continuous_linearMap_apply_iff`,
  `IsModuleTopology.continuous_linearMap_apply_iff_of_span_eq_top`, promoted by
  `TauCeti.ContinuousRep.ofOrbit` and `TauCeti.ContinuousRep.ofOrbitOfSpanEqTop`): over a
  topological ring `A`, continuity of every orbit map `g ↦ ρ g x` (or on a finite spanning family)
  is equivalent to joint continuity, promotes a `Representation` to a `ContinuousRep`, and
  characterizes the image of `toContRepresentation`
  (`TauCeti.ContinuousRep.mem_range_toContRepresentation_iff_orbit`).
* **Matrix-coefficient continuity**
  (`IsModuleTopology.continuous_linearMap_apply_iff_forall_dual_of_projective`,
  `TauCeti.ModuleTopology.continuous_linearMap_apply_iff_continuous_toMatrix`,
  `TauCeti.ContinuousRep.continuous_matrixCoeff`, `TauCeti.ContinuousRep.ofMatrixCoeff`,
  `TauCeti.ContinuousRep.ofToMatrix`): over a topological semiring `A`, on a finite projective
  module `M`, joint continuity is equivalent to continuity of every matrix coefficient
  `g ↦ φ (ρ g x)` (`φ : Module.Dual A M`, `x : M`), or in a finite basis `b` over a commutative
  topological semiring, continuity of every matrix entry `g ↦ LinearMap.toMatrix b b (ρ g) i j`.

On a discrete carrier `M`, every continuous representation of a group `G` has open point stabilizers
and hence a smooth underlying representation (`TauCeti.ContinuousRep.isOpen_stabilizer_of_discrete`,
`TauCeti.ContinuousRep.isSmooth_toRepresentation_of_discrete`). When right translations on `G` are
continuous (`ContinuousConstSMul Gᵐᵒᵖ G`), smoothness conversely promotes an algebraic
representation on a discrete module to a `ContinuousRep` (`TauCeti.ContinuousRep.ofIsSmooth`).

Equivariance under an open subgroup `H ≤ Γ` also implies continuity
(`TauCeti.ContinuousRep.continuous_uncurry_of_apply_mul`,
`TauCeti.ContinuousRep.continuous_of_apply_mul`), which is how
`TauCeti.ContinuousRep.ofEqOnOpenSubgroup` promotes an algebraic representation on a module
carrying its `A`-module topology to a `ContinuousRep` once it agrees with a `ContinuousRep` on `H`.

On a finite projective module with its module topology, joint continuity implies that `ρ` is
continuous as a map to the endomorphism algebra, also with its module topology, and, for a group
with continuous inversion, as a homomorphism to the general linear group
(`TauCeti.ContinuousRep.continuous_asGroupHom`).

## Main definitions

* `TauCeti.ContinuousRep.ofOrbitOfSpanEqTop`, `TauCeti.ContinuousRep.ofOrbit`,
  `TauCeti.ContinuousRep.ofMatrixCoeff`, `TauCeti.ContinuousRep.ofToMatrix`: constructors for
  `ContinuousRep` on modules carrying their module topology.
* `TauCeti.ContinuousRep.ofEqOnOpenSubgroup`: promotes an algebraic representation on a module
  carrying its `A`-module topology to a `ContinuousRep` when its restriction to an open subgroup
  agrees with a `ContinuousRep`.
* `TauCeti.ContinuousRep.ofIsSmooth`: constructor for `ContinuousRep` on a discrete carrier from a
  smooth representation of a group with continuous right translations.

## Main results

* `TauCeti.ContinuousRep.mem_range_toContRepresentation_iff_orbit`: on a finite module with its
  module topology over a topological ring, a `ContRepresentation` comes from a `ContinuousRep` if
  and only if every orbit map is continuous.
* `TauCeti.ContinuousRep.continuous_matrixCoeff`: every matrix coefficient `g ↦ φ (ρ g x)` is
  continuous when `M` carries its module topology.
* `TauCeti.ContinuousRep.continuous`, `TauCeti.ContinuousRep.continuous_asGroupHom`: a
  continuous representation on a finite projective module with its module topology is continuous as
  a map to `End(M)` and, for a group with continuous inversion, to `GL(M)`.
* `TauCeti.ContinuousRep.isSmooth_toRepresentation_of_discrete`: on a discrete carrier, the
  underlying algebraic representation of a `ContinuousRep` of a group is smooth.
* `TauCeti.ContinuousRep.continuous_uncurry_of_apply_mul`,
  `TauCeti.ContinuousRep.continuous_of_apply_mul`: continuity of functions equivariant under an
  open subgroup.

## References

* H. Darmon, F. Diamond and R. Taylor, *Fermat's Last Theorem*, §2.1, pp. 52–53.
* J. Newton and J. A. Thorne, *Symmetric power functoriality for holomorphic modular forms*, §1.2.
* G. Böckle, M. Harris, C. Khare and J. A. Thorne, *Potential automorphy of `G`-local systems*, §2.
-/

public section

namespace TauCeti.ContinuousRep

/-! ### Orbit characterization of the image of `toContRepresentation` -/

section ContRepresentation

variable {Γ R V : Type*} [Monoid Γ] [TopologicalSpace Γ] [Ring R] [TopologicalSpace R]
  [IsTopologicalSemiring R] [AddCommGroup V] [Module R V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [IsModuleTopology R V] [Module.Finite R V]

/-- On a finite module with its module topology over a topological ring, a `ContRepresentation`
lies in the image of `toContRepresentation` if and only if every orbit map is continuous. -/
theorem mem_range_toContRepresentation_iff_orbit {π : ContRepresentation R Γ V} :
    π ∈ Set.range (toContRepresentation : ContinuousRep Γ R V → ContRepresentation R Γ V) ↔
      ∀ x, Continuous fun g => π g x := by
  rw [mem_range_toContRepresentation_iff]
  exact IsModuleTopology.continuous_linearMap_apply_iff π.toRepresentation

end ContRepresentation

/-! ### Constructors from orbit and matrix-coefficient continuity -/

section OrbitConstructors

variable {Γ A M : Type*} [Monoid Γ] [TopologicalSpace Γ] [Ring A] [TopologicalSpace A]
  [IsTopologicalSemiring A] [AddCommGroup M] [Module A M] [TopologicalSpace M]
  [IsModuleTopology A M]

/-- Constructs a `ContinuousRep` on a module carrying its module topology from orbit continuity on a
finite spanning family. -/
def ofOrbitOfSpanEqTop {ι : Type*} [Finite ι] (ρ : Representation A Γ M) {v : ι → M}
    (hv : Submodule.span A (Set.range v) = ⊤) (horb : ∀ i, Continuous fun g => ρ g (v i)) :
    ContinuousRep Γ A M where
  toRepresentation := ρ
  continuous_action := by
    have := IsModuleTopology.toContinuousAdd A M
    exact (IsModuleTopology.continuous_linearMap_apply_iff_of_span_eq_top ρ hv).mpr horb

@[simp]
theorem coe_ofOrbitOfSpanEqTop {ι : Type*} [Finite ι] (ρ : Representation A Γ M) {v : ι → M}
    (hv : Submodule.span A (Set.range v) = ⊤) (horb : ∀ i, Continuous fun g => ρ g (v i)) :
    ⇑(ofOrbitOfSpanEqTop ρ hv horb) = ρ :=
  (rfl)

@[simp]
theorem toRepresentation_ofOrbitOfSpanEqTop {ι : Type*} [Finite ι] (ρ : Representation A Γ M)
    {v : ι → M} (hv : Submodule.span A (Set.range v) = ⊤)
    (horb : ∀ i, Continuous fun g => ρ g (v i)) :
    (ofOrbitOfSpanEqTop ρ hv horb).toRepresentation = ρ :=
  (rfl)

/-- Constructs a `ContinuousRep` on a finite module carrying its module topology from continuity of
every orbit map `g ↦ ρ g x`. -/
def ofOrbit [Module.Finite A M] (ρ : Representation A Γ M)
    (horb : ∀ x, Continuous fun g => ρ g x) : ContinuousRep Γ A M where
  toRepresentation := ρ
  continuous_action := by
    have := IsModuleTopology.toContinuousAdd A M
    exact (IsModuleTopology.continuous_linearMap_apply_iff ρ).mpr horb

@[simp]
theorem coe_ofOrbit [Module.Finite A M] (ρ : Representation A Γ M)
    (horb : ∀ x, Continuous fun g => ρ g x) :
    ⇑(ofOrbit ρ horb) = ρ :=
  (rfl)

@[simp]
theorem toRepresentation_ofOrbit [Module.Finite A M] (ρ : Representation A Γ M)
    (horb : ∀ x, Continuous fun g => ρ g x) :
    (ofOrbit ρ horb).toRepresentation = ρ :=
  (rfl)

end OrbitConstructors

section MatrixCoeffConstructors

variable {Γ A M : Type*} [Monoid Γ] [TopologicalSpace Γ] [Semiring A] [TopologicalSpace A]
  [IsTopologicalSemiring A] [AddCommMonoid M] [Module A M] [TopologicalSpace M]
  [IsModuleTopology A M]

/-- Every matrix coefficient `g ↦ φ (ρ g x)` of a continuous representation on a module carrying
its module topology is continuous. -/
@[fun_prop]
theorem continuous_matrixCoeff (ρ : ContinuousRep Γ A M) (φ : Module.Dual A M) (x : M) :
    Continuous fun g => φ (ρ g x) :=
  (IsModuleTopology.continuous_of_linearMap φ).comp (ρ.continuous_orbit x)

/-- Constructs a `ContinuousRep` on a finite projective module carrying its module topology from
continuity of every matrix coefficient `g ↦ φ (ρ g x)`. -/
def ofMatrixCoeff [Module.Projective A M] [Module.Finite A M] (ρ : Representation A Γ M)
    (hcoeff : ∀ (φ : Module.Dual A M) (x : M), Continuous fun g => φ (ρ g x)) :
    ContinuousRep Γ A M where
  toRepresentation := ρ
  continuous_action :=
    (IsModuleTopology.continuous_linearMap_apply_iff_forall_dual_of_projective ρ).mpr hcoeff

@[simp]
theorem coe_ofMatrixCoeff [Module.Projective A M] [Module.Finite A M] (ρ : Representation A Γ M)
    (hcoeff : ∀ (φ : Module.Dual A M) (x : M), Continuous fun g => φ (ρ g x)) :
    ⇑(ofMatrixCoeff ρ hcoeff) = ρ :=
  (rfl)

@[simp]
theorem toRepresentation_ofMatrixCoeff [Module.Projective A M] [Module.Finite A M]
    (ρ : Representation A Γ M)
    (hcoeff : ∀ (φ : Module.Dual A M) (x : M), Continuous fun g => φ (ρ g x)) :
    (ofMatrixCoeff ρ hcoeff).toRepresentation = ρ :=
  (rfl)

end MatrixCoeffConstructors

section OfToMatrix

variable {Γ A M : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommSemiring A] [TopologicalSpace A]
  [IsTopologicalSemiring A] [AddCommMonoid M] [Module A M] [TopologicalSpace M]
  [IsModuleTopology A M]

/-- Constructs a `ContinuousRep` on a module with finite basis `b` and module topology from
continuity of the matrix entries `g ↦ LinearMap.toMatrix b b (ρ g) i j`. -/
def ofToMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Representation A Γ M)
    (b : Module.Basis ι A M)
    (hmat : ∀ i j, Continuous fun g => LinearMap.toMatrix b b (ρ g) i j) :
    ContinuousRep Γ A M where
  toRepresentation := ρ
  continuous_action :=
    (ModuleTopology.continuous_linearMap_apply_iff_continuous_toMatrix b b ρ).mpr
      (continuous_matrix hmat)

@[simp]
theorem coe_ofToMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Representation A Γ M)
    (b : Module.Basis ι A M)
    (hmat : ∀ i j, Continuous fun g => LinearMap.toMatrix b b (ρ g) i j) :
    ⇑(ofToMatrix ρ b hmat) = ρ :=
  (rfl)

@[simp]
theorem toRepresentation_ofToMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Representation A Γ M) (b : Module.Basis ι A M)
    (hmat : ∀ i j, Continuous fun g => LinearMap.toMatrix b b (ρ g) i j) :
    (ofToMatrix ρ b hmat).toRepresentation = ρ :=
  (rfl)

end OfToMatrix

/-! ### Continuity into the general linear group -/

section GeneralLinearGroup

variable {Γ A M : Type*} [TopologicalSpace Γ] [CommSemiring A] [TopologicalSpace A]
  [AddCommMonoid M] [Module A M] [TopologicalSpace M]
  [IsModuleTopology A M] [Module.Finite A M] [Module.Projective A M]

/-- The operators of a continuous representation on a finite projective module with its module
topology depend continuously on the group element, for the module topology on the endomorphism
algebra. -/
@[fun_prop]
protected theorem continuous [Monoid Γ] (ρ : ContinuousRep Γ A M) : Continuous ρ :=
  (IsModuleTopology.continuous_linearMap_iff_forall_apply _).2 ρ.continuous_orbit

/-- **A continuous representation is a continuous homomorphism to the general linear group.** For a
group with continuous inversion acting on a finite projective module with its module topology,
`ρ : Γ → GL(M)` is continuous for the units topology on `GL(M)`. -/
@[fun_prop]
theorem continuous_asGroupHom [Group Γ] [ContinuousInv Γ] (ρ : ContinuousRep Γ A M) :
    Continuous ρ.toRepresentation.asGroupHom :=
  (MonoidHom.continuous_iff_continuous_val _).2 <|
    ρ.continuous.congr fun g ↦ by rw [Representation.asGroupHom_apply, coe_toRepresentation]

end GeneralLinearGroup

/-! ### Discrete stabilizers and smooth representations -/

section Discrete

variable {Γ G A M : Type*} [Monoid Γ] [TopologicalSpace Γ]
  [Group G] [TopologicalSpace G] [Semiring A]
  [AddCommMonoid M] [Module A M] [TopologicalSpace M] [DiscreteTopology M]

/-- On a discrete carrier, every point stabilizer of a `ContinuousRep` is open. -/
theorem isOpen_stabilizer_of_discrete (ρ : ContinuousRep Γ A M) (x : M) :
    IsOpen {g : Γ | ρ g x = x} :=
  (isOpen_discrete {x}).preimage (ρ.continuous_orbit x)

/-- On a discrete carrier, the algebraic representation underlying a `ContinuousRep` of a group is
smooth. -/
instance isSmooth_toRepresentation_of_discrete (ρ : ContinuousRep G A M) :
    ρ.toRepresentation.IsSmooth :=
  ⟨fun x => ρ.isOpen_stabilizer_of_discrete x⟩

/-- Constructs a `ContinuousRep` on a discrete module from a smooth representation of a group with
continuous right translations. -/
def ofIsSmooth [ContinuousConstSMul Gᵐᵒᵖ G] (ρ : Representation A G M) [ρ.IsSmooth] :
    ContinuousRep G A M where
  toRepresentation := ρ
  continuous_action := ρ.continuous_iff_isSmooth.mpr inferInstance

@[simp]
theorem coe_ofIsSmooth [ContinuousConstSMul Gᵐᵒᵖ G] (ρ : Representation A G M) [ρ.IsSmooth] :
    ⇑(ofIsSmooth ρ) = ρ :=
  (rfl)

@[simp]
theorem toRepresentation_ofIsSmooth [ContinuousConstSMul Gᵐᵒᵖ G] (ρ : Representation A G M)
    [ρ.IsSmooth] :
    (ofIsSmooth ρ).toRepresentation = ρ :=
  (rfl)

end Discrete

section OpenSubgroup

variable {Γ A U : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Semiring A]
  [AddCommMonoid U] [Module A U] [TopologicalSpace U] {H : Subgroup Γ}

/-- **Equivariant functions are continuous.** Let `H` be an open subgroup of `Γ` and `σ` a jointly
continuous representation of `H`. A family `F p : Γ → U` with `F p (h * x) = σ h (F p x)`,
continuous in `p` at each point of `Γ`, is jointly continuous: near `(p₀, x)` it is
`(p, y) ↦ σ (y * x⁻¹) (F p x)`. -/
theorem continuous_uncurry_of_apply_mul {P : Type*} [TopologicalSpace P]
    (σ : ContinuousRep H A U) (hH : IsOpen (H : Set Γ)) {F : P → Γ → U}
    (hF : ∀ p (h : H) x, F p (h * x) = σ h (F p x))
    (hc : ∀ x, Continuous fun p => F p x) : Continuous fun q : P × Γ => F q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨p₀, x⟩ => ?_
  -- on `P × H`, the translate `(p, y) ↦ F p (y * x)` is `σ y (F p x)`
  have hk : ContinuousOn (fun q : P × Γ => F q.1 (q.2 * x)) (Set.univ ×ˢ (H : Set Γ)) := by
    have e : (Set.univ ×ˢ (H : Set Γ)).domRestrict (fun q : P × Γ => F q.1 (q.2 * x)) =
        fun q => σ ⟨q.val.2, q.property.2⟩ (F q.val.1 x) :=
      funext fun q => hF q.val.1 ⟨q.val.2, q.property.2⟩ x
    rw [continuousOn_iff_continuous_domRestrict, e]
    exact Continuous.continuousRep_apply σ
      ((continuous_snd.comp continuous_subtypeVal).subtype_mk _)
      ((hc x).comp (continuous_fst.comp continuous_subtypeVal))
  have h1 : ContinuousAt (fun q : P × Γ => F q.1 (q.2 * x)) (p₀, 1) :=
    hk.continuousAt (prod_mem_nhds Filter.univ_mem (hH.mem_nhds H.one_mem))
  have h2 : ContinuousAt (fun q : P × Γ => (q.1, q.2 * x⁻¹)) (p₀, x) := by fun_prop
  have := ContinuousAt.comp_of_eq h1 h2 (by simp)
  simpa [Function.comp_def] using this

/-- **Equivariant functions are continuous.** For an open subgroup `H` of `Γ`, every function
`f : Γ → U` with `f (h * x) = σ h (f x)` is continuous. -/
theorem continuous_of_apply_mul (σ : ContinuousRep H A U) (hH : IsOpen (H : Set Γ))
    {f : Γ → U} (hf : ∀ (h : H) x, f (h * x) = σ h (f x)) : Continuous f :=
  (continuous_uncurry_of_apply_mul (P := Unit) σ hH (F := fun _ => f) (fun _ => hf)
    fun _ => continuous_const).comp
    (continuous_const.prodMk continuous_id : Continuous fun x : Γ => ((), x))

end OpenSubgroup

section OpenSubgroupModuleTopology

variable {Γ A U : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [Semiring A] [TopologicalSpace A]
  [AddCommMonoid U] [Module A U] [TopologicalSpace U] [IsModuleTopology A U]

/-- Constructs a `ContinuousRep` from an algebraic representation `ρ` on a module carrying its
`A`-module topology (`IsModuleTopology A U`) whose restriction to an open subgroup `H` agrees with
a continuous representation `σ`. -/
def ofEqOnOpenSubgroup (ρ : Representation A Γ U)
    {H : Subgroup Γ} (hH : IsOpen (H : Set Γ)) (σ : ContinuousRep H A U)
    (h_eq : ρ.comp H.subtype = σ.toRepresentation) : ContinuousRep Γ A U where
  toRepresentation := ρ
  continuous_action := by
    have : ContinuousAdd U := IsModuleTopology.toContinuousAdd A U
    exact (continuous_uncurry_of_apply_mul (P := U) σ hH (F := fun u g => ρ g u)
      (fun u h g => by
        rw [map_mul, mul_apply_eq_comp]
        simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, ContinuousRep.coe_toRepresentation]
          using congrArg (fun f : Module.End A U => f (ρ g u)) (DFunLike.congr_fun h_eq h))
      fun g => IsModuleTopology.continuous_of_linearMap (ρ g)).comp continuous_swap

@[simp]
theorem coe_ofEqOnOpenSubgroup (ρ : Representation A Γ U)
    {H : Subgroup Γ} (hH : IsOpen (H : Set Γ)) (σ : ContinuousRep H A U)
    (h_eq : ρ.comp H.subtype = σ.toRepresentation) :
    ⇑(ofEqOnOpenSubgroup ρ hH σ h_eq) = ρ :=
  (rfl)

@[simp]
theorem toRepresentation_ofEqOnOpenSubgroup (ρ : Representation A Γ U)
    {H : Subgroup Γ} (hH : IsOpen (H : Set Γ)) (σ : ContinuousRep H A U)
    (h_eq : ρ.comp H.subtype = σ.toRepresentation) :
    (ofEqOnOpenSubgroup ρ hH σ h_eq).toRepresentation = ρ :=
  (rfl)

end OpenSubgroupModuleTopology

end TauCeti.ContinuousRep
