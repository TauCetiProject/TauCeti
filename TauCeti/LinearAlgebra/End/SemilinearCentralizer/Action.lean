/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Submonoid.Units
public import TauCeti.Algebra.Module.Submodule.Pointwise
public import TauCeti.LinearAlgebra.Dimension.Submodule
public import TauCeti.LinearAlgebra.End.SemilinearCentralizer.Basic

/-!
# Actions of the centralizer of a semilinear map

Let `φ` be a semilinear endomorphism. The units of its centralizer are precisely the
linear automorphisms commuting with `φ`. The pointwise action on families of submodules
therefore gives a criterion for two filtrations to be in the same orbit. A *single*
linear equivalence commuting with `φ` must carry every level of one to the corresponding
level of the other.

The centralizer acts on stable submodules and stable decreasing filtrations, even when
`φ` is not bijective. The orbit criterion also applies to filtrations whose levels need
not be stable. A stable submodule moves with the ambient filtration, so its restricted
operator and the dimensions of all induced levels are preserved.

The motivating case is the Frobenius action on filtrations in the proof of
Lawrence–Venkatesh, Proposition 3.4. The centralizer of Frobenius is contained in the
centralizer of each iterate. Applying `Submonoid.orbit_units_mono` to this inclusion shows
that the orbits of the unit group can only grow.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  proof of Proposition 3.4.
-/

public section

open scoped Pointwise
open TauCeti

namespace TauCeti.semilinearCentralizer

variable {F E V : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    [AddCommMonoid V] [Module E V] [Module F V] [IsScalarTower F E V]
    {σ : E →+* E} {hσ : ∀ a : F, σ (algebraMap F E a) = algebraMap F E a}
    {φ : V →ₛₗ[σ] V}

/-- An element of the general linear group is in the unit subgroup of the centralizer
exactly when it commutes with `φ`. The inverse then commutes automatically. -/
@[simp]
theorem _root_.LinearMap.GeneralLinearGroup.mem_semilinearCentralizer_units_iff
    (g : LinearMap.GeneralLinearGroup E V) :
    g ∈ (semilinearCentralizer F σ hσ φ).toSubmonoid.units ↔ Function.Commute g φ := by
  simp only [Submonoid.mem_units_iff, Subsemiring.mem_toSubmonoid,
    Subalgebra.mem_toSubsemiring, mem_semilinearCentralizer_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rw [← LinearMap.GeneralLinearGroup.coe_toLinearEquiv] at h
  exact Function.Semiconj.inverse_left h g.toLinearEquiv.left_inv g.toLinearEquiv.right_inv

private theorem commute_smul (a : semilinearCentralizer F σ hσ φ) :
    Function.Commute (a • ·) φ := by
  intro x
  simp only [Subalgebra.smul_def, Module.End.smul_def]
  exact mem_semilinearCentralizer_iff.mp a.property x

/-- The action of the units on the ambient module realizes every commuting linear
automorphism. -/
@[simp high]
theorem _root_.LinearEquiv.mem_range_toModuleAut_semilinearCentralizer_iff (e : V ≃ₗ[E] V) :
    e ∈ (DistribMulAction.toModuleAut E V :
      (semilinearCentralizer F σ hσ φ)ˣ →* (V ≃ₗ[E] V)).range ↔ Function.Commute e φ := by
  constructor
  · rintro ⟨u, rfl⟩ x
    simp only [DistribMulAction.toModuleAut_apply, DistribMulAction.toLinearEquiv_apply,
      Units.smul_def]
    exact commute_smul u.val x
  · intro h
    have hg : LinearMap.GeneralLinearGroup.ofLinearEquiv e ∈
        (semilinearCentralizer F σ hσ φ).toSubmonoid.units := by
      simpa using h
    refine ⟨(semilinearCentralizer F σ hσ φ).toSubmonoid.unitsEquivUnitsType
      ⟨_, hg⟩, ?_⟩
    ext x
    exact ((semilinearCentralizer F σ hσ φ).toSubmonoid.smul_unitsEquivUnitsType
      ⟨_, hg⟩ x).trans (LinearMap.GeneralLinearGroup.ofLinearEquiv_smul e x)

private theorem smul_apply_eq_map {ι : Type*} (u : (semilinearCentralizer F σ hσ φ)ˣ)
    (P : ι → Submodule E V) (i : ι) :
    (u • P) i = (P i).map (DistribMulAction.toModuleAut E V u).toLinearMap := by
  rw [Pi.smul_apply, DistribMulAction.toModuleAut_apply]
  exact (Submodule.map_toLinearEquiv_eq_pointwise_smul u (P i)).symm

/-- Two families of submodules lie in one orbit of the unit group precisely when
one commuting automorphism identifies them level by level. -/
theorem mem_orbit_iff {ι : Type*} (P Q : ι → Submodule E V) :
    Q ∈ MulAction.orbit (semilinearCentralizer F σ hσ φ)ˣ P ↔
      ∃ e : V ≃ₗ[E] V, Function.Commute e φ ∧ ∀ i, (P i).map e.toLinearMap = Q i := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨DistribMulAction.toModuleAut E V u, ?_, fun i ↦ ?_⟩
    · exact (LinearEquiv.mem_range_toModuleAut_semilinearCentralizer_iff
        (hσ := hσ) _).mp ⟨u, rfl⟩
    · exact (smul_apply_eq_map u P i).symm
  · rintro ⟨e, he, h⟩
    obtain ⟨u, rfl⟩ := (e.mem_range_toModuleAut_semilinearCentralizer_iff
      (hσ := hσ)).mpr he
    refine ⟨u, funext fun i ↦ ?_⟩
    exact (smul_apply_eq_map u P i).trans (h i)

/-- Two submodules lie in one orbit of the unit group precisely when a linear
automorphism commuting with `φ` maps one onto the other. -/
theorem _root_.Submodule.mem_orbit_semilinearCentralizer_units_iff (P Q : Submodule E V) :
    Q ∈ MulAction.orbit (semilinearCentralizer F σ hσ φ)ˣ P ↔
      ∃ e : V ≃ₗ[E] V, Function.Commute e φ ∧ P.map e.toLinearMap = Q := by
  simpa [MulAction.mem_orbit_iff, Pi.smul_apply, funext_iff] using
    (mem_orbit_iff (hσ := hσ) (φ := φ) (fun _ : Unit ↦ P) (fun _ ↦ Q))

section Iterate

variable {K : Type*} [CommSemiring K] [Algebra K E] [Module K V] [IsScalarTower K E V]
    {τ : E →+* E} {hτ : ∀ a : K, τ (algebraMap K E a) = algebraMap K E a}
    {ψ : V →ₛₗ[τ] V}

/-- Every commuting endomorphism also commutes with an iterate, even when the
two centralizers are defined over different rings of fixed scalars. -/
theorem toSubmonoid_le_of_iterate {n : ℕ} (hψ : ⇑ψ = φ^[n]) :
    (semilinearCentralizer F σ hσ φ).toSubmonoid ≤
      (semilinearCentralizer K τ hτ ψ).toSubmonoid := by
  intro f hf
  have hc : Function.Commute f φ := mem_semilinearCentralizer_iff.mp hf
  apply mem_semilinearCentralizer_iff.mpr
  rw [hψ]
  exact hc.iterate_right n

/-- The subgroup of commuting invertible maps can only grow upon iteration. -/
theorem units_le_of_iterate {n : ℕ} (hψ : ⇑ψ = φ^[n]) :
    (semilinearCentralizer F σ hσ φ).toSubmonoid.units ≤
      (semilinearCentralizer K τ hτ ψ).toSubmonoid.units :=
  Submonoid.units_mono (toSubmonoid_le_of_iterate hψ)

/-- Inclusion of the two unit subgroups gives inclusion of their orbits on any
space with an endomorphism action, including submodules and filtrations. -/
theorem orbit_mono {X : Type*} [MulAction (Module.End E V) X] (x : X)
    (h : (semilinearCentralizer F σ hσ φ).toSubmonoid.units ≤
      (semilinearCentralizer K τ hτ ψ).toSubmonoid.units) :
    MulAction.orbit (semilinearCentralizer F σ hσ φ)ˣ x ⊆
      MulAction.orbit (semilinearCentralizer K τ hτ ψ)ˣ x :=
  Submonoid.orbit_units_mono h x

end Iterate

/-- Any member of the centralizer transports a pair of submodules related by `φ`. -/
theorem mapsTo_smul (a : semilinearCentralizer F σ hσ φ) {P Q : Submodule E V}
    (h : Set.MapsTo φ P Q) : Set.MapsTo φ (a • P : Submodule E V) (a • Q : Submodule E V) := by
  -- The carrier of each translated submodule is the image under scalar multiplication.
  exact Function.Semiconj.mapsTo_image (commute_smul a) h

/-- A unit of the centralizer preserves and reflects incidence under `φ`. -/
@[simp]
theorem _root_.Units.mapsTo_smul_semilinearCentralizer_iff
    (u : (semilinearCentralizer F σ hσ φ)ˣ) (P Q : Submodule E V) :
    Set.MapsTo φ (u • P : Submodule E V) (u • Q : Submodule E V) ↔ Set.MapsTo φ P Q := by
  have transport (v : (semilinearCentralizer F σ hσ φ)ˣ) {S T : Submodule E V}
      (h : Set.MapsTo φ S T) :
      Set.MapsTo φ (v • S : Submodule E V) (v • T : Submodule E V) := by
    rw [Units.smul_def, Units.smul_def]
    exact mapsTo_smul v.val h
  refine ⟨fun h ↦ ?_, transport u⟩
  simpa only [inv_smul_smul] using transport u⁻¹ h

section Restrict

variable (u : (semilinearCentralizer F σ hσ φ)ˣ) (W : Submodule E V)

-- The pointwise action induced by a linear group action and the action inherited from
-- units are definitionally equal, but `simp` distinguishes their instances on `u • W`.
-- Give the restriction the unit action in its target so both coercion lemmas apply.
/-- The equivalence from a submodule to its translate under a unit of the centralizer. -/
def _root_.Units.semilinearCentralizerEquiv : W ≃ₗ[E] ↥(u • W) :=
  Submodule.equivSMul u W

/-- The restricted equivalence acts by the given unit. -/
@[simp]
theorem _root_.Units.coe_semilinearCentralizerEquiv_apply (x : W) :
    ↑(u.semilinearCentralizerEquiv W x) = u • (x : V) :=
  Submodule.coe_equivSMul_apply u W x

/-- The inverse of the restricted equivalence acts by the inverse unit. -/
@[simp]
theorem _root_.Units.coe_semilinearCentralizerEquiv_symm_apply (y : ↥(u • W)) :
    ↑((u.semilinearCentralizerEquiv W).symm y) = u⁻¹ • (y : V) :=
  Submodule.coe_equivSMul_symm_apply u W y

/-- On a stable submodule the specified unit intertwines the restricted operators. -/
theorem _root_.Units.semiconj_restrict_semilinearCentralizer (hW : ∀ x ∈ W, φ x ∈ W) :
    Function.Semiconj (u.semilinearCentralizerEquiv W) (φ.restrict hW)
      (φ.restrict (p := u • W) (fun _ hx ↦
        (u.mapsTo_smul_semilinearCentralizer_iff W W).mpr (fun x ↦ hW x) hx)) := by
  intro x
  apply Subtype.ext
  simpa only [Units.coe_semilinearCentralizerEquiv_apply u W, LinearMap.coe_restrict_apply,
    Units.smul_def] using commute_smul u.val x

end Restrict

/-- A stable submodule and its induced filtration transport together along an orbit.
The same isomorphism intertwines the restricted semilinear maps and respects every level.
In particular, all the dimensions of intersections with the filtration agree. -/
theorem exists_equiv_restrict_of_mem_orbit {ι : Type*} {P Q : ι → Submodule E V}
    (h : Q ∈ MulAction.orbit (semilinearCentralizer F σ hσ φ)ˣ P)
    (W : Submodule E V) (hW : ∀ x ∈ W, φ x ∈ W) :
    ∃ (W' : Submodule E V) (hW' : ∀ x ∈ W', φ x ∈ W') (e : W ≃ₗ[E] W'),
      Function.Semiconj e (φ.restrict hW) (φ.restrict hW') ∧
      (∀ i (x : W), (e x : V) ∈ Q i ↔ (x : V) ∈ P i) ∧
      ∀ i, Module.rank E ↥(W' ⊓ Q i) = Module.rank E ↥(W ⊓ P i) := by
  obtain ⟨u, rfl⟩ := h
  have hw' := (u.mapsTo_smul_semilinearCentralizer_iff W W).mpr (fun x ↦ hW x)
  refine ⟨u • W, fun _ hx ↦ hw' hx, u.semilinearCentralizerEquiv W,
    u.semiconj_restrict_semilinearCentralizer W hW, ?_,
    fun i ↦ Submodule.rank_smul_inf u W (P i)⟩
  exact fun i x ↦ Submodule.equivSMul_apply_mem_smul_iff u W (P i) x

variable (F σ hσ φ)

/-- The submodules stable under `φ`, with the action of its centralizer. -/
def stableSubmodules :
    SubMulAction (semilinearCentralizer F σ hσ φ) (Submodule E V) where
  carrier := {P | Set.MapsTo φ P P}
  smul_mem' a _ h := mapsTo_smul a h

/-- The decreasing filtrations by `φ`-stable submodules, with the levelwise centralizer
action. The unit group acts by restriction. -/
def stableFiltrations (ι : Type*) [Preorder ι] :
    SubMulAction (semilinearCentralizer F σ hσ φ) (ι → Submodule E V) where
  carrier := {P | Antitone P ∧ ∀ i, Set.MapsTo φ (P i) (P i)}
  smul_mem' a P h := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ mapsTo_smul a (h.2 i)⟩
    simpa only [Pi.smul_apply, Subalgebra.smul_def] using smul_le_smul_left a.val (h.1 hij)

variable {F σ hσ φ}

/-- Membership in the stable submodule action is precisely stability under `φ`. -/
@[simp]
theorem _root_.Submodule.mem_semilinearCentralizer_stableSubmodules_iff (P : Submodule E V) :
    P ∈ stableSubmodules F σ hσ φ ↔ Set.MapsTo φ P P :=
  Iff.rfl

/-- A decreasing filtration is stable when `φ` preserves each level. -/
@[simp]
theorem mem_stableFiltrations_iff {ι : Type*} [Preorder ι] (P : ι → Submodule E V) :
    P ∈ stableFiltrations F σ hσ φ ι ↔ Antitone P ∧ ∀ i, Set.MapsTo φ (P i) (P i) :=
  Iff.rfl

end TauCeti.semilinearCentralizer
