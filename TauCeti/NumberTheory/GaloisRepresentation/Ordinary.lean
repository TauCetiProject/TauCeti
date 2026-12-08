/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.GeometricArtinMap
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Framed
public import TauCeti.RingTheory.AlgebraicCharacter
public import TauCeti.RingTheory.Deformation.DeterminantOrdinary
import TauCeti.NumberTheory.ClassFieldTheory.Local.GaloisCharacter
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Scalar

/-!
# Local Galois representations ordinary of a labelled weight

For a finite extension `K/ℚ_p` and a coefficient field `E` containing its embeddings, a dominant
weight `λ` gives a prescribed algebraic character of the units for each graded line of an
ordinary flag. With geometric reciprocity the exponent at the embedding `τ`, on the line with
zero-based index `i`, is `-(λ_τ(i.rev) + i)`. In particular, weight zero in rank two prescribes
exponents `0` and `-1`, in that order.

The ordinary condition requires agreement on an open subgroup of the units. The semistable
ordinary condition requires agreement on all units. Both conditions use the ordered
triangularization of the framed representation, so the same basis must work for the entire
Galois group. The coefficient ring may be a topological `E`-algebra.

## References

* J. Newton and J. A. Thorne, *Symmetric power functoriality for Hilbert modular forms*,
  Definition 2.5(2), arXiv:2212.03595v2.
* G. Boxer, F. Calegari, T. Gee and V. Pilloni, *Modularity theorems for abelian surfaces*,
  Definition 5.6.8, arXiv:2502.20645v1.
-/

public section

noncomputable section

open Filter Matrix Topology

namespace TauCeti.GaloisRep

variable {p n : ℕ} [Fact p.Prime]
  {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FinitePadicExtension K p]
  {E : Type*} [Field E] [Algebra ℚ_[p] E] [Fintype (K →ₐ[ℚ_[p]] E)]

/-- The algebraic character prescribed on the `i`-th line of the ordinary flag, read via geometric
reciprocity. The line index starts at zero, and the flag starts with the invariant line. -/
def ordinaryWeightCharacter (lam : (K →ₐ[ℚ_[p]] E) → DominantWeight n) (i : Fin n) :
    Kˣ →* Eˣ :=
  algebraicCharacter ℚ_[p] K E fun τ ↦ -((lam τ).val i.rev + (i.val : ℤ))

/-- The value of the prescribed character is the product of the labelled powers of the input. -/
theorem ordinaryWeightCharacter_apply (lam : (K →ₐ[ℚ_[p]] E) → DominantWeight n)
    (i : Fin n) (u : Kˣ) :
    ordinaryWeightCharacter lam i u =
      ∏ τ : K →ₐ[ℚ_[p]] E, (Units.map (τ : K →* E) u) ^ (-((lam τ).val i.rev + (i.val : ℤ))) :=
  algebraicCharacter_apply _ _

variable {A : Type*} [CommRing A] [TopologicalSpace A] [Algebra E A]

/-- A framed representation has an ordinary flag at depth `m` if its ordered graded
characters agree with the characters prescribed by `lam` on the unit subgroup of depth `m` via
geometric reciprocity. The embedding count requires the coefficient field to contain all
embeddings of `K`. Depth zero tests the full group of units of the ring of integers. -/
def HasOrdinaryFlagAt (ρ : Field.absoluteGaloisGroup K →ₜ* GL (Fin n) A)
    (lam : (K →ₐ[ℚ_[p]] E) → DominantWeight n) (m : ℕ) : Prop :=
  Fintype.card (K →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] K ∧
    ∃ χ : Fin n → Field.absoluteGaloisGroupAbelianization K →ₜ* Aˣ,
      Deformation.HasOrderedTriangularization ρ.toMonoidHom
        (fun i ↦ (χ i).toMonoidHom.comp (QuotientGroup.mk' _)) ∧
      ∀ i (u : Kˣ), u ∈ unitFiltration K m →
        χ i (ClassFieldTheory.geometricArtinMap K u) =
          Units.map (algebraMap E A : E →* A) (ordinaryWeightCharacter lam i u)

/-- A framed representation is ordinary of weight `lam` if it admits an ordered ordinary flag
whose graded characters have the prescribed algebraic part on some open unit subgroup. -/
def IsOrdinaryOfWeight (ρ : Field.absoluteGaloisGroup K →ₜ* GL (Fin n) A)
    (lam : (K →ₐ[ℚ_[p]] E) → DominantWeight n) : Prop :=
  ∃ m : ℕ, HasOrdinaryFlagAt ρ lam m

/-- A framed representation is semistable ordinary of weight `lam` if it admits an ordered
ordinary flag whose graded characters have exactly the prescribed values on units. -/
def IsSemistableOrdinaryOfWeight (ρ : Field.absoluteGaloisGroup K →ₜ* GL (Fin n) A)
    (lam : (K →ₐ[ℚ_[p]] E) → DominantWeight n) : Prop :=
  HasOrdinaryFlagAt ρ lam 0

variable {ρ : Field.absoluteGaloisGroup K →ₜ* GL (Fin n) A}
  {lam : (K →ₐ[ℚ_[p]] E) → DominantWeight n} {m : ℕ}

/-- Characterizes an ordinary flag at depth `m` by its graded characters and their values
on the unit filtration. -/
theorem hasOrdinaryFlagAt_iff :
    HasOrdinaryFlagAt ρ lam m ↔
      Fintype.card (K →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] K ∧
      ∃ χ : Fin n → Field.absoluteGaloisGroupAbelianization K →ₜ* Aˣ,
        Deformation.HasOrderedTriangularization ρ.toMonoidHom
          (fun i ↦ (χ i).toMonoidHom.comp (QuotientGroup.mk' _)) ∧
        ∀ i (u : Kˣ), u ∈ unitFiltration K m →
          χ i (ClassFieldTheory.geometricArtinMap K u) =
            Units.map (algebraMap E A : E →* A) (ordinaryWeightCharacter lam i u) :=
  Iff.rfl

/-- An ordinary representation admits an ordinary flag on some step of the unit filtration. -/
theorem isOrdinaryOfWeight_iff :
    IsOrdinaryOfWeight ρ lam ↔ ∃ m : ℕ, HasOrdinaryFlagAt ρ lam m :=
  Iff.rfl

/-- The semistable ordinary condition tests the zeroth step of the unit filtration. -/
theorem isSemistableOrdinaryOfWeight_iff :
    IsSemistableOrdinaryOfWeight ρ lam ↔ HasOrdinaryFlagAt ρ lam 0 :=
  Iff.rfl

/-- The same ordinary flag works on every deeper unit subgroup. -/
theorem HasOrdinaryFlagAt.of_le (h : HasOrdinaryFlagAt ρ lam m) {m' : ℕ} (hm : m ≤ m') :
    HasOrdinaryFlagAt ρ lam m' := by
  obtain ⟨hsplit, χ, hχ, hweight⟩ := hasOrdinaryFlagAt_iff.mp h
  exact hasOrdinaryFlagAt_iff.mpr
    ⟨hsplit, χ, hχ, fun i u hu ↦ hweight i u (unitFiltration_antitone hm hu)⟩

/-- A representation is ordinary if and only if the ordered graded characters agree with the
prescribed algebraic characters near the identity. Each character may be tested on its own
neighborhood. -/
theorem isOrdinaryOfWeight_iff_eventuallyEq :
    IsOrdinaryOfWeight ρ lam ↔
      Fintype.card (K →ₐ[ℚ_[p]] E) = Module.finrank ℚ_[p] K ∧
      ∃ χ : Fin n → Field.absoluteGaloisGroupAbelianization K →ₜ* Aˣ,
        Deformation.HasOrderedTriangularization ρ.toMonoidHom
          (fun i ↦ (χ i).toMonoidHom.comp (QuotientGroup.mk' _)) ∧
        ∀ i, (fun u ↦ χ i (ClassFieldTheory.geometricArtinMap K u)) =ᶠ[𝓝 (1 : Kˣ)]
          fun u ↦ Units.map (algebraMap E A : E →* A) (ordinaryWeightCharacter lam i u) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := isOrdinaryOfWeight_iff.mp h
    obtain ⟨hsplit, χ, hχ, hweight⟩ := hasOrdinaryFlagAt_iff.mp hm
    refine ⟨hsplit, χ, hχ, fun i ↦ ?_⟩
    filter_upwards [unitFiltration_mem_nhds_one (K := K) m] with u hu
    exact hweight i u hu
  · rintro ⟨hsplit, χ, hχ, hweight⟩
    obtain ⟨m, -, hm⟩ :=
      (hasBasis_nhds_one_unitFiltration (K := K)).mem_iff.mp (eventually_all.mpr hweight)
    exact isOrdinaryOfWeight_iff.mpr
      ⟨m, hasOrdinaryFlagAt_iff.mpr ⟨hsplit, χ, hχ, fun i _ hu ↦ hm hu i⟩⟩

/-- Every semistable ordinary representation is ordinary of the same weight. -/
theorem IsSemistableOrdinaryOfWeight.isOrdinaryOfWeight
    (h : IsSemistableOrdinaryOfWeight ρ lam) : IsOrdinaryOfWeight ρ lam :=
  isOrdinaryOfWeight_iff.mpr ⟨0, isSemistableOrdinaryOfWeight_iff.mp h⟩

section Map

variable {B : Type*} [CommRing B] [TopologicalSpace B] [Algebra E B]

/-- A continuous change of coefficients carries an ordinary flag to an ordinary flag with the same
weight and depth. -/
theorem HasOrdinaryFlagAt.map (h : HasOrdinaryFlagAt ρ lam m)
    (f : A →ₐ[E] B) (hf : Continuous f) :
    HasOrdinaryFlagAt (ContinuousRep.framedMap f.toRingHom hf ρ) lam m := by
  obtain ⟨hsplit, χ, hχ, hweight⟩ := hasOrdinaryFlagAt_iff.mp h
  let fUnits : Aˣ →ₜ* Bˣ :=
    ⟨Units.map (f : A →* B), hf.units_map _⟩
  refine hasOrdinaryFlagAt_iff.mpr ⟨hsplit, fun i ↦ fUnits.comp (χ i), ?_, ?_⟩
  · have hρ : (ContinuousRep.framedMap f.toRingHom hf ρ).toMonoidHom =
        (GeneralLinearGroup.map f.toRingHom).comp ρ.toMonoidHom := by
      refine MonoidHom.ext fun g ↦ Units.ext ?_
      rw [MonoidHom.comp_apply]
      change (ContinuousRep.framedMap f.toRingHom hf ρ g : Matrix (Fin n) (Fin n) B) =
        ↑(GeneralLinearGroup.map f.toRingHom (ρ g))
      rw [ContinuousRep.coe_framedMap_apply]
      ext i j
      rw [Matrix.map_apply, GeneralLinearGroup.map_apply]
    rw [hρ]
    exact hχ.map f.toRingHom
  · intro i u hu
    simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply]
    rw [hweight i u hu]
    exact Units.ext (f.commutes (ordinaryWeightCharacter lam i u : E))

/-- Ordinary representations are preserved by continuous change of coefficients. -/
theorem IsOrdinaryOfWeight.map (h : IsOrdinaryOfWeight ρ lam)
    (f : A →ₐ[E] B) (hf : Continuous f) :
    IsOrdinaryOfWeight (ContinuousRep.framedMap f.toRingHom hf ρ) lam := by
  obtain ⟨m, hm⟩ := isOrdinaryOfWeight_iff.mp h
  exact isOrdinaryOfWeight_iff.mpr ⟨m, hm.map f hf⟩

/-- Semistable ordinary representations are preserved by continuous change of coefficients. -/
theorem IsSemistableOrdinaryOfWeight.map (h : IsSemistableOrdinaryOfWeight ρ lam)
    (f : A →ₐ[E] B) (hf : Continuous f) :
    IsSemistableOrdinaryOfWeight (ContinuousRep.framedMap f.toRingHom hf ρ) lam :=
  isSemistableOrdinaryOfWeight_iff.mpr ((isSemistableOrdinaryOfWeight_iff.mp h).map f hf)

end Map

/-- Over `ℚ_p` the cyclotomic character has weight `-1` with geometric reciprocity. -/
example (p : ℕ) [Fact p.Prime] :
    let χ := (padicIntUnitsInclusion p).comp (abelianizedLocalCyclotomicCharacter p ℚ_[p])
    let scalar : ℚ_[p]ˣ →ₜ* GL (Fin 1) ℚ_[p] :=
      ⟨GeneralLinearGroup.scalar (Fin 1), GeneralLinearGroup.continuous_scalar⟩
    let proj := Subgroup.quotientMkContinuousMonoidHom
      (commutator (Field.absoluteGaloisGroup ℚ_[p])).topologicalClosure
    IsSemistableOrdinaryOfWeight (scalar.comp (χ.comp proj))
      (fun _ : ℚ_[p] →ₐ[ℚ_[p]] ℚ_[p] ↦ ⟨fun _ ↦ -1, fun _ _ _ ↦ le_rfl⟩) := by
  dsimp only
  apply isSemistableOrdinaryOfWeight_iff.mpr
  refine hasOrdinaryFlagAt_iff.mpr
    ⟨by simp, fun _ ↦ (padicIntUnitsInclusion p).comp
      (abelianizedLocalCyclotomicCharacter p ℚ_[p]), ?_, ?_⟩
  · refine Deformation.hasOrderedTriangularization_iff.mpr ⟨1, fun g ↦ ⟨?_, ?_⟩⟩
    · exact fun _ _ hij ↦ (hij.ne (Subsingleton.elim _ _)).elim
    · intro i
      simp [ContinuousMonoidHom.coe_comp, Matrix.scalar_apply]
  · intro i u hu
    have hval : (u : ℚ_[p]).valuation = 0 := by
      simp only [← Padic.toAdd_normalizedValuation_eq_valuation,
        (normalizedValuation_eq_one_iff _).2 ((mem_unitFiltration_zero u).1 hu),
        toAdd_one]
    have hpart : padicIntUnitsInclusion p (padicUnitPart p u) = u := by
      simpa only [hval, zpow_zero, one_mul] using
        padicPrimeUnit_zpow_mul_padicIntUnitsInclusion_padicUnitPart u
    rw [ContinuousMonoidHom.coe_comp, Function.comp_apply,
      ClassFieldTheory.abelianizedLocalCyclotomicCharacter_geometricArtinMap_padic,
      hpart]
    rw [ordinaryWeightCharacter, algebraicCharacter_self]
    simp

end TauCeti.GaloisRep
