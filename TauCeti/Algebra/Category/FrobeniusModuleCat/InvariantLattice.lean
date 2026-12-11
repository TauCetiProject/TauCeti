/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
public import TauCeti.Algebra.Module.Lattice

/-!
# Invariant lattices in difference modules

An invariant lattice is a full lattice preserved by the Frobenius and its inverse.
Horizontal injections and surjections transport such lattices by pullback and image,
respectively. On a stable submodule the Frobenius restricts to a semilinear equivalence
over the coefficient ring.
-/

public noncomputable section

open CategoryTheory Function
open scoped ModuleCat.Algebra

universe u

namespace TauCeti.FrobeniusModuleCat

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K : Type u} [Field K] {τ : K ≃+* K}
variable (R : Type u) [CommRing R] [Algebra R K]

/-- A difference module has an invariant lattice if some full lattice over `R` is preserved
by the Frobenius and its inverse. -/
def HasInvariantLattice (M : FrobeniusModuleCat (τ : K →+* K)) : Prop :=
  ∃ L : Submodule R M.carrier, L.IsFullLattice K ∧
    Set.MapsTo M.frobenius L L ∧ Set.MapsTo M.frobeniusEquiv.symm L L

variable {R} {M N : FrobeniusModuleCat (τ : K →+* K)}

/-- A witness for an invariant lattice consists of a full lattice and its stability under
both the Frobenius and its inverse. -/
theorem hasInvariantLattice_iff :
    M.HasInvariantLattice R ↔ ∃ L : Submodule R M.carrier, L.IsFullLattice K ∧
      Set.MapsTo M.frobenius L L ∧ Set.MapsTo M.frobeniusEquiv.symm L L :=
  (Iff.rfl)

/-- A difference module with a full invariant lattice is finite-dimensional. -/
theorem HasInvariantLattice.finiteDimensional (hM : M.HasInvariantLattice R) :
    FiniteDimensional K M.carrier := by
  obtain ⟨L, hL, _, _⟩ := hM
  exact Submodule.IsFullLattice.finiteDimensional K L

/-- Pull an invariant lattice back along an injective horizontal map. -/
theorem HasInvariantLattice.of_injective [IsNoetherianRing R] [IsFractionRing R K]
    (hN : N.HasInvariantLattice R) (f : M ⟶ N) (hf : Injective f.hom.f) :
    M.HasInvariantLattice R := by
  obtain ⟨L, hL, hF, hFinv⟩ := hN
  refine ⟨L.comap (f.hom.f.hom.restrictScalars R),
    L.isFullLattice_comap f.hom.f.hom hf, ?_, ?_⟩
  · intro x hx
    exact Submodule.mem_comap.mpr ((map_frobenius f x).symm ▸ hF hx)
  · intro x hx
    exact Submodule.mem_comap.mpr ((map_frobeniusEquiv_symm f x).symm ▸ hFinv hx)

/-- Push an invariant lattice forward along a surjective horizontal map. -/
theorem HasInvariantLattice.of_surjective [IsFractionRing R K]
    (hM : M.HasInvariantLattice R) (f : M ⟶ N) (hf : Surjective f.hom.f) :
    N.HasInvariantLattice R := by
  obtain ⟨L, hL, hF, hFinv⟩ := hM
  refine ⟨L.map (f.hom.f.hom.restrictScalars R), L.isFullLattice_map f.hom.f.hom hf, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨M.frobenius x, hF hx, map_frobenius f x⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨M.frobeniusEquiv.symm x, hFinv hx, map_frobeniusEquiv_symm f x⟩

/-- Isomorphic difference modules have equivalent invariant-lattice conditions. -/
theorem hasInvariantLattice_iff_of_iso (e : M ≅ N) :
    M.HasInvariantLattice R ↔ N.HasInvariantLattice R := by
  suffices transport : ∀ {P Q : FrobeniusModuleCat (τ : K →+* K)},
      (P ≅ Q) → P.HasInvariantLattice R → Q.HasInvariantLattice R from
    ⟨transport e, transport e.symm⟩
  rintro P Q i ⟨L, hL, hF, hFinv⟩
  let f : P.carrier ≃ₗ[K] Q.carrier := ((forget (τ : K →+* K)).mapIso i).toLinearEquiv
  refine ⟨L.map (f.toLinearMap.restrictScalars R), Submodule.IsFullLattice.map L f, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨P.frobenius x, hF hx, map_frobenius i.hom x⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨P.frobeniusEquiv.symm x, hFinv hx, map_frobeniusEquiv_symm i.hom x⟩

variable {ρ : R ≃+* R}
variable (hρ : Semiconj (algebraMap R K) ρ τ)

variable (M) in
include hρ in
/-- The Frobenius restricts to a semilinear automorphism of any submodule stable under both
the Frobenius and its inverse. -/
def restrictFrobeniusEquiv (L : Submodule R M.carrier)
    (hF : Set.MapsTo M.frobenius L L) (hFinv : Set.MapsTo M.frobeniusEquiv.symm L L) :
    L ≃ₛₗ[(ρ : R →+* R)] L where
  toFun x := ⟨M.frobenius x, hF x.property⟩
  invFun x := ⟨M.frobeniusEquiv.symm x, hFinv x.property⟩
  left_inv x := Subtype.ext (M.frobeniusEquiv_symm_frobenius x)
  right_inv x := Subtype.ext (M.frobenius_frobeniusEquiv_symm x)
  map_add' x y := Subtype.ext (M.frobenius.map_add x y)
  map_smul' r x := Subtype.ext (by
    simp only [Submodule.coe_smul]
    calc
      M.frobenius (r • (x : M.carrier)) = τ (algebraMap R K r) • M.frobenius x := by
        rw [← algebraMap_smul K r (x : M.carrier), LinearMap.map_smulₛₗ, RingEquiv.coe_toRingHom]
      _ = ρ r • M.frobenius x := by rw [← hρ r, algebraMap_smul])

variable (M) in
/-- The restricted Frobenius agrees with the ambient Frobenius on elements of the submodule. -/
@[simp]
theorem coe_restrictFrobeniusEquiv_apply (L : Submodule R M.carrier)
    (hF : Set.MapsTo M.frobenius L L) (hFinv : Set.MapsTo M.frobeniusEquiv.symm L L) (x : L) :
    (M.restrictFrobeniusEquiv hρ L hF hFinv x : M.carrier) = M.frobenius x :=
  (rfl)

variable (M) in
/-- The inverse of the restricted Frobenius agrees with the ambient inverse on the submodule. -/
@[simp]
theorem coe_restrictFrobeniusEquiv_symm_apply (L : Submodule R M.carrier)
    (hF : Set.MapsTo M.frobenius L L) (hFinv : Set.MapsTo M.frobeniusEquiv.symm L L) (x : L) :
    ((M.restrictFrobeniusEquiv hρ L hF hFinv).symm x : M.carrier) = M.frobeniusEquiv.symm x :=
  (rfl)

end TauCeti.FrobeniusModuleCat
