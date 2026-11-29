/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.Homology.Linear
public import TauCeti.Algebra.Homology.SquareZero
public import TauCeti.Algebra.Module.Equiv.Basic
public import TauCeti.Algebra.MvPolynomial.AevalConstX
public import TauCeti.KnotTheory.Grid.XHomotopy.Complex
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# Unblocked grid homology as a module over `R[U]`

The unblocked grid homology `GH⁻(G)` of a grid diagram `G` of size `n` is the homology of the
unblocked complex `GC⁻(G)`, a module over `R[V₀, …, V_{n-1}]` (`unblockedHomology`). The
`X`-marking homotopies show that two variables `V_c`, `V_{c'}` whose columns lie on the same link
component act identically on it (`X_smul_unblockedHomology_eq_of_sameCycle`). Consequently every
polynomial acts on `GH⁻(G)` as does its image under any renaming of the variables that keeps each
column on its component (`smul_unblockedHomology_eq_rename_smul`).

For a knot grid all variables lie on one component, so the action of `R[V₀, …, V_{n-1}]` factors
through the evaluation `π : R[V₀, …, V_{n-1}] → R[U]` sending every `V_c` to `U`: `GH⁻(G)` is
annihilated by the kernel of `π` (`IsKnot.isTorsionBySet_unblockedHomology`). Since `π` is
surjective, this makes `GH⁻(G)` a module over `R[U]` (`IsKnot.unblockedHomologyModule`), with
`π p` acting as `p` (`IsKnot.aeval_smul_unblockedHomology`) and in particular `U` acting as any
one of the variables `V_c` (`IsKnot.X_smul_unblockedHomology`). The construction involves no
choice of a distinguished column. This is the `𝔽[U]`-module structure on the grid homology of a
knot through which the concordance invariant `τ` is defined.

Concretely, `GH⁻(G)` is the quotient `ker ∂⁻ ⧸ im ∂⁻` of the cycles of `GC⁻(G)` by the boundaries
(`unblockedHomologyIso`), so every class is the class of a cycle (`unblockedHomologyClass`), and a
cycle has zero class exactly when it is a boundary. Structure on `GC⁻(G)` that the differential
respects, such as the Alexander grading, descends to this quotient.

## Main definitions

* `TauCeti.GridDiagram.unblockedHomology`: the unblocked grid homology `GH⁻`.
* `TauCeti.GridDiagram.unblockedHomologyBaseModule`: the coefficient-ring action obtained by
  restricting the polynomial action.
* `TauCeti.GridDiagram.unblockedHomologyIso`: `GH⁻` is `ker ∂⁻ ⧸ im ∂⁻`.
* `TauCeti.GridDiagram.unblockedHomologyClass`: the class in `GH⁻` of a cycle.
* `TauCeti.GridDiagram.unblockedHomologyEquivOfIntertwining`: the equivalence of unblocked grid
  homologies induced by a semilinear equivalence intertwining the differentials.
* `TauCeti.GridDiagram.IsKnot.unblockedHomologyModule`: the `R[U]`-module structure on the
  unblocked grid homology of a knot grid.
* `TauCeti.GridDiagram.IsKnot.unblockedHomologyLinearMapOfSemilinear`: a map between knot grid
  homologies that is semilinear along a ring homomorphism commuting with `V_j ↦ U`, as an
  `R[U]`-linear map.

## Main results

* `TauCeti.GridDiagram.X_smul_unblockedHomology_eq_of_sameCycle`: variables on the same
  component act identically on `GH⁻`.
* `TauCeti.GridDiagram.smul_unblockedHomology_eq_rename_smul`: renaming the variables within
  components does not change the action of a polynomial on `GH⁻`.
* `TauCeti.GridDiagram.unblockedHomologyClass_surjective` and
  `TauCeti.GridDiagram.unblockedHomologyClass_eq_zero_iff`: every class is the class of a cycle,
  and a cycle has zero class exactly when it is a boundary.
* `TauCeti.GridDiagram.unblockedHomologyEquivOfIntertwining_unblockedHomologyClass`: the
  equivalence induced by an intertwining map sends the class of a cycle `z` to the class of its
  image.
* `TauCeti.GridDiagram.IsKnot.isTorsionBySet_unblockedHomology`: for a knot grid, `GH⁻` is
  annihilated by the kernel of `R[V₀, …, V_{n-1}] → R[U]`.
* `TauCeti.GridDiagram.IsKnot.aeval_smul_unblockedHomology` and
  `TauCeti.GridDiagram.IsKnot.X_smul_unblockedHomology`: the action of `R[U]` on `GH⁻` of a knot
  grid.
* `TauCeti.GridDiagram.IsKnot.isScalarTower_unblockedHomology`: the coefficient action agrees
  with the `R[U]`-module structure.
* `TauCeti.GridDiagram.IsKnot.isTorsion_unblockedHomology_iff_of_eq`: equal knot grids have
  unblocked homology modules that are torsion simultaneously.
* `TauCeti.GridDiagram.IsKnot.isTorsion_unblockedHomology_swapColumns_swapColumns_iff`: exchanging
  the same two columns twice does not change whether `GH⁻` of a knot grid is torsion.

## References

This is Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and Links*, Section 4.6: by
Lemma 4.6.9 the variables of a knot grid act identically on `GH⁻`, which is thereby regarded as a
module over `𝔽[U]`.
-/

public section

open CategoryTheory

namespace TauCeti

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n) (R : Type*) [CommRing R] [CharP R 2]

/-- The unblocked grid homology `GH⁻(G)`: the homology of the unblocked grid complex, a module over
the polynomial ring `R[V₀, …, V_{n-1}]`. -/
noncomputable abbrev unblockedHomology : ModuleCat (MvPolynomial (Fin n) R) :=
  (G.unblockedComplex R).homology ()

/-- Restriction of the polynomial action on grid homology along the coefficient embedding. -/
noncomputable instance unblockedHomologyBaseModule : Module R (G.unblockedHomology R) :=
  Module.compHom _ (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)

/-- The coefficient action on grid homology agrees with the polynomial action through the
coefficient embedding. -/
instance unblockedHomologyBaseScalarTower :
    IsScalarTower R (MvPolynomial (Fin n) R) (G.unblockedHomology R) :=
  IsScalarTower.of_compHom R (MvPolynomial (Fin n) R) _

variable {G R}

/-- Two variables whose columns lie on the same link component act identically on the unblocked
grid homology. -/
theorem X_smul_unblockedHomology_eq_of_sameCycle {c c' : Fin n}
    (h : G.componentPerm.SameCycle c c') (x : G.unblockedHomology R) :
    (MvPolynomial.X c : MvPolynomial (Fin n) R) • x =
      (MvPolynomial.X c' : MvPolynomial (Fin n) R) • x := by
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  have hmap := congrArg (fun f => f.hom x)
    (G.homologyMap_X_smul_eq_of_pow_componentPerm_apply R i hi)
  simpa using hmap

/-- Every polynomial acts on the unblocked grid homology as its image under a renaming of the
variables that keeps each column on its link component. -/
theorem smul_unblockedHomology_eq_rename_smul (f : Fin n → Fin n)
    (hf : ∀ c, G.componentPerm.SameCycle c (f c)) (p : MvPolynomial (Fin n) R)
    (x : G.unblockedHomology R) :
    p • x = MvPolynomial.rename f p • x := by
  induction p using MvPolynomial.induction_on generalizing x with
  | C r => rw [MvPolynomial.rename_C]
  | add p q hp hq => rw [add_smul, hp, hq, map_add, add_smul]
  | mul_X p c hp =>
    rw [mul_smul, hp, X_smul_unblockedHomology_eq_of_sameCycle (hf c), map_mul,
      MvPolynomial.rename_X, mul_smul]

/-! ### Cycles and boundaries -/

section Quotient

variable (G R)

/-- The unblocked complex with its unique object and differential spelled out, so that its
homology is the homology of the unblocked grid differential in the sense of
`LinearMap.homology`. -/
noncomputable abbrev unblockedComplex' :
    HomologicalComplex (ModuleCat (MvPolynomial (Fin n) R)) (ComplexShape.refl Unit) where
  X _ := ModuleCat.of (MvPolynomial (Fin n) R) (GridChainMinus R n)
  d _ _ := ModuleCat.ofHom (G.unblockedDifferential R)
  d_comp_d' _ _ _ _ _ :=
    ((G.unblockedDifferential R).shortComplex (G.unblockedDifferential_comp_self_eq_zero R)).zero

/-- The unblocked complex is isomorphic to its spelled-out form `unblockedComplex'`. -/
noncomputable def unblockedComplexIso : G.unblockedComplex R ≅ G.unblockedComplex' R :=
  HomologicalComplex.Hom.isoOfComponents (fun i ↦ eqToIso (G.unblockedComplex_X R i)) (by
    rintro ⟨⟩ ⟨⟩ -
    simp)

/-- The components of `unblockedComplexIso` are the identifications `unblockedComplex_X` of the
unique object. -/
@[simp]
theorem unblockedComplexIso_hom_f (i : Unit) :
    (G.unblockedComplexIso R).hom.f i = eqToHom (G.unblockedComplex_X R i) :=
  (rfl)

/-- The unblocked grid homology `GH⁻` is the homology `ker ∂⁻ ⧸ im ∂⁻` of the unblocked grid
differential: the cycles of `GC⁻` modulo the boundaries. -/
noncomputable def unblockedHomologyIso :
    G.unblockedHomology R ≅
      ModuleCat.of (MvPolynomial (Fin n) R)
        ((G.unblockedDifferential R).homology (G.unblockedDifferential_comp_self_eq_zero R)) :=
  HomologicalComplex.homologyMapIso (G.unblockedComplexIso R) () ≪≫
    (G.unblockedComplex' R).homologyIsoSc' () () () rfl rfl ≪≫
      (G.unblockedDifferential R).homologyIso (G.unblockedDifferential_comp_self_eq_zero R)

/-- The linear map sending a cycle of `GC⁻` to its class in `GH⁻`. -/
noncomputable def unblockedHomologyClass :
    LinearMap.ker (G.unblockedDifferential R) →ₗ[MvPolynomial (Fin n) R] G.unblockedHomology R :=
  (G.unblockedHomologyIso R).inv.hom ∘ₗ
    (G.unblockedDifferential R).homologyπ (G.unblockedDifferential_comp_self_eq_zero R)

/-- Under `unblockedHomologyIso`, the class of a cycle is its class modulo the boundaries. -/
@[simp]
theorem unblockedHomologyIso_hom_unblockedHomologyClass
    (z : LinearMap.ker (G.unblockedDifferential R)) :
    (G.unblockedHomologyIso R).hom (G.unblockedHomologyClass R z) =
      (G.unblockedDifferential R).homologyπ (G.unblockedDifferential_comp_self_eq_zero R) z := by
  simp [unblockedHomologyClass]

/-- Every class in `GH⁻` is represented by a cycle. -/
theorem unblockedHomologyClass_surjective : Function.Surjective (G.unblockedHomologyClass R) := by
  rw [unblockedHomologyClass, LinearMap.coe_comp]
  exact ((ModuleCat.epi_iff_surjective (G.unblockedHomologyIso R).inv).mp inferInstance).comp
    ((G.unblockedDifferential R).homologyπ_surjective
      (G.unblockedDifferential_comp_self_eq_zero R))

/-- A cycle represents zero in `GH⁻` exactly when it is a boundary. -/
@[simp]
theorem unblockedHomologyClass_eq_zero_iff (z : LinearMap.ker (G.unblockedDifferential R)) :
    G.unblockedHomologyClass R z = 0 ↔ (z : GridChainMinus R n) ∈
      LinearMap.range (G.unblockedDifferential R) := by
  rw [← LinearMap.homologyπ_eq_zero_iff (G.unblockedDifferential R)
    (G.unblockedDifferential_comp_self_eq_zero R),
    ← unblockedHomologyIso_hom_unblockedHomologyClass,
    ← map_zero (G.unblockedHomologyIso R).hom.hom]
  exact ((ModuleCat.mono_iff_injective _).mp inferInstance).eq_iff.symm

/-- Transporting a homology class along an equality of grid diagrams yields the homology class
of the transported cycle. -/
theorem cast_unblockedHomologyClass {D : GridDiagram n} (h : D = G)
    (z : LinearMap.ker (D.unblockedDifferential R)) :
    _root_.cast (congrArg (fun H : GridDiagram n ↦ ↥(H.unblockedHomology R)) h)
        (D.unblockedHomologyClass R z) =
      G.unblockedHomologyClass R ⟨z, h ▸ z.property⟩ := by
  subst h
  rfl

end Quotient

section HomologyMap

variable {m : ℕ} (G' : GridDiagram m)

/-- A class-compatible surjective map on unblocked homology lifts cycles modulo boundaries. -/
theorem exists_sub_map_mem_range_unblockedDifferential_of_surjective
    (f : GridChainMinus R m → GridChainMinus R n)
    (hf : ∀ z ∈ LinearMap.ker (G'.unblockedDifferential R),
      f z ∈ LinearMap.ker (G.unblockedDifferential R))
    (F : G'.unblockedHomology R → G.unblockedHomology R)
    (hF : ∀ (z : LinearMap.ker (G'.unblockedDifferential R))
      (hz : f z ∈ LinearMap.ker (G.unblockedDifferential R)),
      F (G'.unblockedHomologyClass R z) = G.unblockedHomologyClass R ⟨f z, hz⟩)
    (h : Function.Surjective F) {c : GridChainMinus R n}
    (hc : c ∈ LinearMap.ker (G.unblockedDifferential R)) :
    ∃ z ∈ LinearMap.ker (G'.unblockedDifferential R),
      c - f z ∈ LinearMap.range (G.unblockedDifferential R) := by
  obtain ⟨y, hy⟩ := h (G.unblockedHomologyClass R ⟨c, hc⟩)
  obtain ⟨z, rfl⟩ := G'.unblockedHomologyClass_surjective R y
  have hz : f z ∈ LinearMap.ker (G.unblockedDifferential R) := hf z z.property
  rw [hF z hz] at hy
  have he : G.unblockedHomologyClass R (⟨c, hc⟩ - ⟨f z, hz⟩) = 0 := by
    calc
      _ = G.unblockedHomologyClass R ⟨c, hc⟩ -
          G.unblockedHomologyClass R ⟨f z, hz⟩ := map_sub _ _ _
      _ = 0 := sub_eq_zero.mpr hy.symm
  exact ⟨z, z.property, (G.unblockedHomologyClass_eq_zero_iff R _).1 he⟩

/-- A class-compatible injective map on unblocked homology reflects boundaries of cycles. -/
theorem mem_range_unblockedDifferential_of_map_mem_range_of_injective
    (f : GridChainMinus R m → GridChainMinus R n)
    {𝓕 : Type*} [FunLike 𝓕 (G'.unblockedHomology R) (G.unblockedHomology R)]
    [ZeroHomClass 𝓕 (G'.unblockedHomology R) (G.unblockedHomology R)] (F : 𝓕)
    (hF : ∀ (z : LinearMap.ker (G'.unblockedDifferential R))
      (hz : f z ∈ LinearMap.ker (G.unblockedDifferential R)),
      F (G'.unblockedHomologyClass R z) = G.unblockedHomologyClass R ⟨f z, hz⟩)
    (h : Function.Injective F) {z : GridChainMinus R m}
    (hz : z ∈ LinearMap.ker (G'.unblockedDifferential R))
    (hb : f z ∈ LinearMap.range (G.unblockedDifferential R)) :
    z ∈ LinearMap.range (G'.unblockedDifferential R) := by
  have hfz : f z ∈ LinearMap.ker (G.unblockedDifferential R) :=
    (LinearMap.range_le_ker_iff.mpr (G.unblockedDifferential_comp_self_eq_zero R)) hb
  apply (G'.unblockedHomologyClass_eq_zero_iff R ⟨z, hz⟩).1
  apply h
  rw [map_zero, hF ⟨z, hz⟩ hfz, unblockedHomologyClass_eq_zero_iff]
  exact hb

end HomologyMap

/-! ### The equivalence induced by an intertwining map -/

section Intertwining

variable (G R) (G' : GridDiagram n)
  {σ σ' : MvPolynomial (Fin n) R →+* MvPolynomial (Fin n) R} [RingHomInvPair σ σ']
  [RingHomInvPair σ' σ] (e : GridChainMinus R n ≃ₛₗ[σ] GridChainMinus R n)
  (he : ∀ c, G'.unblockedDifferential R (e c) = e (G.unblockedDifferential R c))

include he

omit [CharP R 2] in
/-- A map intertwining two unblocked differentials sends cycles to cycles. -/
theorem map_mem_ker_unblockedDifferential_of_intertwining {c : GridChainMinus R n}
    (hc : c ∈ LinearMap.ker (G.unblockedDifferential R)) :
    e c ∈ LinearMap.ker (G'.unblockedDifferential R) := by
  rw [LinearMap.mem_ker] at hc ⊢
  rw [he, hc, map_zero]

/-- The semilinear equivalence of cycle submodules induced by an equivalence intertwining two
unblocked differentials. -/
private noncomputable def unblockedCyclesEquivOfIntertwining :
    LinearMap.ker (G.unblockedDifferential R) ≃ₛₗ[σ] LinearMap.ker (G'.unblockedDifferential R) :=
  e.ofSubmodules _ _
    (LinearMap.map_ker_eq_ker_of_comp_eq (G.unblockedDifferential R) e.surjective e.injective
      (LinearMap.ext he))

omit [CharP R 2] in
/-- The cycle equivalence acts on underlying chains by `e`. -/
@[simp]
private theorem coe_unblockedCyclesEquivOfIntertwining_apply
    (z : LinearMap.ker (G.unblockedDifferential R)) :
    (G.unblockedCyclesEquivOfIntertwining R G' e he z : GridChainMinus R n) = e z :=
  e.ofSubmodules_apply _ z

/-- The cycle equivalence carries boundaries onto boundaries. -/
private theorem map_boundariesInKer_unblockedCyclesEquivOfIntertwining :
    (G.unblockedDifferential R).boundariesInKer.map
        (G.unblockedCyclesEquivOfIntertwining R G' e he :
          LinearMap.ker (G.unblockedDifferential R) →ₛₗ[σ]
            LinearMap.ker (G'.unblockedDifferential R)) =
      (G'.unblockedDifferential R).boundariesInKer := by
  have hrange := e.map_range_of_intertwine _ _ he
  ext z
  simp only [Submodule.mem_map, LinearMap.mem_boundariesInKer, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [coe_unblockedCyclesEquivOfIntertwining_apply, ← hrange]
    exact Submodule.mem_map_of_mem hw
  · intro hz
    rw [← hrange] at hz
    obtain ⟨w, ⟨v, rfl⟩, hwz⟩ := hz
    refine ⟨⟨G.unblockedDifferential R v, ?_⟩, ⟨v, rfl⟩, Subtype.ext ?_⟩
    · rw [LinearMap.mem_ker, ← LinearMap.comp_apply, unblockedDifferential_comp_self_eq_zero,
        LinearMap.zero_apply]
    · rw [coe_unblockedCyclesEquivOfIntertwining_apply]
      exact hwz

/-- **The equivalence of unblocked grid homologies induced by an intertwining map.** A
semilinear equivalence `e` of chain modules with `∂⁻' ∘ e = e ∘ ∂⁻` induces a semilinear
equivalence `GH⁻(G) ≃ GH⁻(G')`, sending the class of a cycle `z` to the class of `e z`. -/
noncomputable def unblockedHomologyEquivOfIntertwining :
    G.unblockedHomology R ≃ₛₗ[σ] G'.unblockedHomology R :=
  (G.unblockedHomologyIso R).toLinearEquiv.trans <|
    (Submodule.Quotient.equiv _ _ (G.unblockedCyclesEquivOfIntertwining R G' e he)
      (G.map_boundariesInKer_unblockedCyclesEquivOfIntertwining R G' e he)).trans
        (G'.unblockedHomologyIso R).toLinearEquiv.symm

/-- `unblockedHomologyEquivOfIntertwining` sends the class of a cycle `z` to the class of its
image. -/
@[simp]
theorem unblockedHomologyEquivOfIntertwining_unblockedHomologyClass
    (z : LinearMap.ker (G.unblockedDifferential R)) :
    G.unblockedHomologyEquivOfIntertwining R G' e he (G.unblockedHomologyClass R z) =
      G'.unblockedHomologyClass R
        ⟨e z, G.map_mem_ker_unblockedDifferential_of_intertwining R G' e he z.property⟩ := by
  simp only [unblockedHomologyEquivOfIntertwining, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_eq]
  rw [Iso.toLinearEquiv_apply, Iso.toLinearEquiv_apply,
    unblockedHomologyIso_hom_unblockedHomologyClass,
    unblockedHomologyIso_hom_unblockedHomologyClass]
  simp only [LinearMap.homologyπ_apply, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  exact congrArg _ (Subtype.ext (G.coe_unblockedCyclesEquivOfIntertwining_apply R G' e he z))

end Intertwining

namespace IsKnot

/-- On a knot grid every polynomial acts on the unblocked grid homology as its renaming with every
variable replaced by one fixed variable `V_c`. -/
private theorem smul_eq_rename_const_smul (hG : G.IsKnot) (c : Fin n)
    (p : MvPolynomial (Fin n) R) (x : G.unblockedHomology R) :
    p • x = MvPolynomial.rename (fun _ => c) p • x :=
  smul_unblockedHomology_eq_rename_smul _ (fun c' => hG.sameCycle_componentPerm c' c) p x

/-- On a knot grid the unblocked grid homology is annihilated by the kernel of the evaluation
`R[V₀, …, V_{n-1}] → R[U]` sending every variable to `U`. -/
theorem isTorsionBySet_unblockedHomology (hG : G.IsKnot) :
    Module.IsTorsionBySet (MvPolynomial (Fin n) R) (G.unblockedHomology R)
      (RingHom.ker (MvPolynomial.aeval (R := R) fun _ : Fin n => (Polynomial.X : Polynomial R)) :
        Set (MvPolynomial (Fin n) R)) := by
  intro x ⟨p, hp⟩
  have : NeZero n := ⟨hG.ne_zero⟩
  rw [smul_eq_rename_const_smul hG 0, MvPolynomial.rename_const_eq_aeval_aeval_X,
    (RingHom.mem_ker).mp hp, map_zero, zero_smul]

variable (R) in
/-- The `R[U]`-module structure on the unblocked grid homology of a knot grid: a polynomial `q`
acts as any `p ∈ R[V₀, …, V_{n-1}]` with `p(U, …, U) = q`, so `U` acts as each variable `V_c`. -/
@[instance_reducible]
noncomputable def unblockedHomologyModule (hG : G.IsKnot) :
    Module (Polynomial R) (G.unblockedHomology R) :=
  letI := (isTorsionBySet_unblockedHomology (R := R) hG).module
  haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hG.ne_zero⟩⟩
  Module.compHom _ (Ideal.quotientKerAlgEquivOfSurjective
    (MvPolynomial.aeval_const_X_surjective (Fin n) R)).symm.toRingHom

/-- The `R[U]`-action on the unblocked grid homology of a knot grid is the action of the
quotient `R[V₀, …, V_{n-1}] ⧸ ker π` transported along `R[V₀, …, V_{n-1}] ⧸ ker π ≃ R[U]`. -/
private theorem smul_unblockedHomology_def (hG : G.IsKnot)
    (hπ : Function.Surjective
      (MvPolynomial.aeval (R := R) fun _ : Fin n => (Polynomial.X : Polynomial R)))
    (q : Polynomial R) (x : G.unblockedHomology R) :
    letI := (isTorsionBySet_unblockedHomology (R := R) hG).module
    letI := unblockedHomologyModule R hG
    q • x = (Ideal.quotientKerAlgEquivOfSurjective hπ).symm q • x :=
  rfl

/-- On a knot grid, the evaluation `p(U, …, U)` of a polynomial acts on the unblocked grid
homology as `p` does. -/
@[simp]
theorem aeval_smul_unblockedHomology (hG : G.IsKnot) (p : MvPolynomial (Fin n) R)
    (x : G.unblockedHomology R) :
    letI := unblockedHomologyModule R hG
    MvPolynomial.aeval (fun _ => (Polynomial.X : Polynomial R)) p • x = p • x := by
  let _ := (isTorsionBySet_unblockedHomology (R := R) hG).module
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hG.ne_zero⟩⟩
  rw [smul_unblockedHomology_def hG (MvPolynomial.aeval_const_X_surjective (Fin n) R),
    Ideal.quotientKerAlgEquivOfSurjective_symm_apply, Module.IsTorsionBySet.mk_smul]

/-- On a knot grid, `U` acts on the unblocked grid homology as each variable `V_c`. -/
theorem X_smul_unblockedHomology (hG : G.IsKnot) (c : Fin n) (x : G.unblockedHomology R) :
    letI := unblockedHomologyModule R hG
    (Polynomial.X : Polynomial R) • x = (MvPolynomial.X c : MvPolynomial (Fin n) R) • x := by
  simpa using aeval_smul_unblockedHomology hG (MvPolynomial.X c) x

/-- The coefficient action on knot grid homology agrees with the constant polynomials in the
`R[U]`-module structure. -/
theorem isScalarTower_unblockedHomology (hG : G.IsKnot) :
    letI := hG.unblockedHomologyModule R
    IsScalarTower R (Polynomial R) (G.unblockedHomology R) := by
  let _ := hG.unblockedHomologyModule R
  apply IsScalarTower.of_algebraMap_smul
  intro r y
  have h := hG.aeval_smul_unblockedHomology (MvPolynomial.C r) y
  have hbase : r • y = (MvPolynomial.C r : MvPolynomial (Fin n) R) • y :=
    IsScalarTower.algebraMap_smul (MvPolynomial (Fin n) R) r y
  simpa only [MvPolynomial.aeval_C, hbase] using h

section Semilinear

variable {m : ℕ} {G' : GridDiagram m}

variable (R) in
/-- A map between the unblocked homologies of two knot grids that is semilinear along a ring
homomorphism `σ` of the polynomial rings commuting with the evaluation `V_j ↦ U`, such as a
renaming of the variables, as an `R[U]`-linear map. Since `U` acts on both homologies as any one
grid variable, the semilinearity along `σ` becomes linearity over `R[U]`. -/
noncomputable def unblockedHomologyLinearMapOfSemilinear (hG : G.IsKnot) (hG' : G'.IsKnot)
    {σ : MvPolynomial (Fin n) R →+* MvPolynomial (Fin m) R}
    (hσ : ∀ p, MvPolynomial.aeval (fun _ ↦ (Polynomial.X : Polynomial R)) (σ p) =
      MvPolynomial.aeval (fun _ ↦ (Polynomial.X : Polynomial R)) p)
    (f : G.unblockedHomology R →ₛₗ[σ] G'.unblockedHomology R) :
    letI := hG.unblockedHomologyModule R
    letI := hG'.unblockedHomologyModule R
    G.unblockedHomology R →ₗ[Polynomial R] G'.unblockedHomology R :=
  letI := hG.unblockedHomologyModule R
  letI := hG'.unblockedHomologyModule R
  haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hG.ne_zero⟩⟩
  { toFun := f
    map_add' := map_add f
    map_smul' := fun q y ↦ by
      obtain ⟨p, rfl⟩ := MvPolynomial.aeval_const_X_surjective (Fin n) R q
      rw [hG.aeval_smul_unblockedHomology, LinearMap.map_smulₛₗ, RingHom.id_apply, ← hσ,
        hG'.aeval_smul_unblockedHomology] }

/-- The `R[U]`-linear map of a semilinear map between knot grid homologies is that map. -/
@[simp]
theorem coe_unblockedHomologyLinearMapOfSemilinear {hG : G.IsKnot} {hG' : G'.IsKnot}
    {σ : MvPolynomial (Fin n) R →+* MvPolynomial (Fin m) R}
    (hσ : ∀ p, MvPolynomial.aeval (fun _ ↦ (Polynomial.X : Polynomial R)) (σ p) =
      MvPolynomial.aeval (fun _ ↦ (Polynomial.X : Polynomial R)) p)
    (f : G.unblockedHomology R →ₛₗ[σ] G'.unblockedHomology R) :
    ⇑(hG.unblockedHomologyLinearMapOfSemilinear R hG' hσ f) = f :=
  (rfl)

end Semilinear

variable (R) in
/-- Equal knot grids have unblocked homology modules that are torsion simultaneously,
independently of their knot witnesses. -/
theorem isTorsion_unblockedHomology_iff_of_eq {G₁ : GridDiagram n} (hG : G.IsKnot)
    {hG₁ : G₁.IsKnot} (h : G₁ = G) :
    letI := hG.unblockedHomologyModule R
    letI := hG₁.unblockedHomologyModule R
    Module.IsTorsion (Polynomial R) (G₁.unblockedHomology R) ↔
      Module.IsTorsion (Polynomial R) (G.unblockedHomology R) := by
  subst h
  exact Iff.rfl

variable (R) in
/-- Exchanging the same two columns twice returns the original knot grid, whose `GH⁻` is torsion
exactly when it was before. -/
theorem isTorsion_unblockedHomology_swapColumns_swapColumns_iff (hG : G.IsKnot) (a b : Fin n) :
    letI := hG.unblockedHomologyModule R
    letI := ((hG.swapColumns a b).swapColumns a b).unblockedHomologyModule R
    Module.IsTorsion (Polynomial R)
        (((G.swapColumns a b).swapColumns a b).unblockedHomology R) ↔
      Module.IsTorsion (Polynomial R) (G.unblockedHomology R) :=
  hG.isTorsion_unblockedHomology_iff_of_eq R (G.swapColumns_swapColumns a b)

end IsKnot

end GridDiagram

end TauCeti
