/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.SemilinearEquiv
public import TauCeti.Algebra.Category.FrobeniusModuleCat.RestrictScalars
public import TauCeti.Algebra.Module.Lattice

/-!
# Invariant lattices in difference modules

An invariant lattice is a full lattice preserved by the Frobenius and its inverse.
Horizontal injections and surjections transport such lattices by pullback and image,
respectively. On a stable submodule the Frobenius restricts to a semilinear equivalence
over the coefficient ring. Horizontal maps restrict to these submodules, and the inclusion
induces a comparison after extending scalars.
-/

public noncomputable section

open CategoryTheory Function
open scoped ChangeOfRings ModuleCat.Algebra

universe u

namespace TauCeti.FrobeniusModuleCat

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

section FullLattice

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

end FullLattice

section StableSubmodule

variable {K : Type u} [CommRing K] {τ : K ≃+* K}
variable {R : Type u} [CommRing R] [Algebra R K]
variable {M : FrobeniusModuleCat (τ : K →+* K)} {ρ : R ≃+* R}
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
        rw [← algebraMap_smul K r (x : M.carrier), LinearMap.map_smulₛₗ, RingHom.coe_coe]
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

variable (M) in
/-- The difference module over `R` carried by a submodule preserved by the Frobenius and its
inverse. -/
-- Expose the definition so the carrier reduces to the submodule.
@[expose]
def restrictToSubmodule (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    (L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier))
    (hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L)
    (hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L) :
    FrobeniusModuleCat (ρ : R →+* R) :=
  letI : Algebra R K := f.toAlgebra
  let F : ModuleCat.of R L ≃ₛₗ[(ρ : R →+* R)] ModuleCat.of R L :=
    M.restrictFrobeniusEquiv (DFunLike.congr_fun hf) L hF hFinv
  have := ModuleCat.isIso_extendScalarsHomEquivSemilinearMap_symm_toLinearMap ρ
    (M := ModuleCat.of R L) (N := ModuleCat.of R L) F
  ofFrobenius (ModuleCat.of R L) F.toLinearMap

variable (M) in
omit [Algebra R K] in
/-- The carrier of the restricted difference module is the stable submodule. -/
@[simp] theorem restrictToSubmodule_carrier
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    (L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier))
    (hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L)
    (hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L) :
    (M.restrictToSubmodule f hf L hF hFinv).carrier = ModuleCat.of R L := (rfl)

variable (M) in
omit [Algebra R K] in
/-- The Frobenius of a stable submodule is the restriction of the ambient Frobenius. -/
@[simp] theorem restrictToSubmodule_frobenius_val
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    (L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier))
    (hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L)
    (hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L)
    (v : (M.restrictToSubmodule f hf L hF hFinv).carrier) :
    ((M.restrictToSubmodule f hf L hF hFinv).frobenius v).val = M.frobenius v.val := by
  let : Algebra R K := f.toAlgebra
  simp only [restrictToSubmodule, frobenius_ofFrobenius]
  exact coe_restrictFrobeniusEquiv_apply M (DFunLike.congr_fun hf) L hF hFinv v

variable (M) in
omit [Algebra R K] in
/-- The inverse Frobenius of a stable submodule is the restriction of the ambient inverse. -/
@[simp] theorem restrictToSubmodule_frobeniusEquiv_symm_val
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    (L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier))
    (hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L)
    (hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L)
    (v : (M.restrictToSubmodule f hf L hF hFinv).carrier) :
    ((M.restrictToSubmodule f hf L hF hFinv).frobeniusEquiv.symm v).val =
      M.frobeniusEquiv.symm v.val := by
  let : Algebra R K := f.toAlgebra
  dsimp only [restrictToSubmodule]
  have hρ' : Semiconj f ρ τ := DFunLike.congr_fun hf
  exact (congrArg (fun F ↦ (F.symm v).val)
    (frobeniusEquiv_ofFrobenius (ModuleCat.of R L) (M.restrictFrobeniusEquiv hρ' L hF hFinv))).trans
      (coe_restrictFrobeniusEquiv_symm_apply M hρ' L hF hFinv v)

omit [Algebra R K] in
/-- A horizontal map that preserves two stable submodules restricts to a horizontal map
between the corresponding difference modules. -/
def restrictToSubmoduleMap {N : FrobeniusModuleCat (τ : K →+* K)}
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    {L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier)}
    {L' : Submodule R ((ModuleCat.restrictScalars f).obj N.carrier)}
    {hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L}
    {hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L}
    {hF' : ∀ ⦃v : N.carrier⦄, v ∈ L' → N.frobenius v ∈ L'}
    {hFinv' : ∀ ⦃v : N.carrier⦄, v ∈ L' → N.frobeniusEquiv.symm v ∈ L'}
    (φ : M ⟶ N) (hφ : ∀ ⦃v : M.carrier⦄, v ∈ L → φ.hom.f v ∈ L') :
    M.restrictToSubmodule f hf L hF hFinv ⟶ N.restrictToSubmodule f hf L' hF' hFinv' :=
  let g := LinearMap.restrict ((ModuleCat.restrictScalars f).map φ.hom.f).hom
    (p := L) (q := L') (fun _ hv ↦ hφ hv)
  have hg (v : L) : (g v).val = φ.hom.f v.val :=
    (LinearMap.coe_restrict_apply _ v).trans (ModuleCat.restrictScalars.map_apply f φ.hom.f v.val)
  homMkOfFrobenius (ModuleCat.ofHom g) fun v ↦ Subtype.ext <| by
    change (g ((M.restrictToSubmodule f hf L hF hFinv).frobenius v)).val =
      ((N.restrictToSubmodule f hf L' hF' hFinv').frobenius (g v)).val
    exact (hg _).trans <|
      (congrArg φ.hom.f (M.restrictToSubmodule_frobenius_val f hf L hF hFinv v)).trans <|
      (map_frobenius φ v.val).trans <|
      ((N.restrictToSubmodule_frobenius_val f hf L' hF' hFinv' (g v)).trans
        (congrArg N.frobenius (hg v))).symm

omit [Algebra R K] in
/-- A restricted horizontal map acts on the submodule by the original map. -/
@[simp] theorem restrictToSubmoduleMap_val {N : FrobeniusModuleCat (τ : K →+* K)}
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    {L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier)}
    {L' : Submodule R ((ModuleCat.restrictScalars f).obj N.carrier)}
    {hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L}
    {hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L}
    {hF' : ∀ ⦃v : N.carrier⦄, v ∈ L' → N.frobenius v ∈ L'}
    {hFinv' : ∀ ⦃v : N.carrier⦄, v ∈ L' → N.frobeniusEquiv.symm v ∈ L'}
    (φ : M ⟶ N) (hφ : ∀ ⦃v : M.carrier⦄, v ∈ L → φ.hom.f v ∈ L')
    (v : (M.restrictToSubmodule f hf L hF hFinv).carrier) :
    ((restrictToSubmoduleMap f hf (hF := hF) (hFinv := hFinv)
      (hF' := hF') (hFinv' := hFinv') φ hφ).hom.f v).val = φ.hom.f v.val := by
  unfold restrictToSubmoduleMap
  erw [homMkOfFrobenius_hom_f, ModuleCat.ofHom_apply]
  exact (LinearMap.coe_restrict_apply _ v).trans
    (ModuleCat.restrictScalars.map_apply f φ.hom.f v.val)

omit [Algebra R K] in
/-- The identity on a difference module restricts to the identity on the stable submodule. -/
@[simp] theorem restrictToSubmoduleMap_id
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    {L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier)}
    {hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L}
    {hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L} :
    restrictToSubmoduleMap f hf (𝟙 M) (fun _ hv ↦ by simpa only [id_hom_f, ModuleCat.id_apply]
      using hv) = 𝟙 (M.restrictToSubmodule f hf L hF hFinv) := by
  apply hom_ext
  apply ConcreteCategory.ext_apply
  intro v
  apply Subtype.ext
  erw [restrictToSubmoduleMap_val, id_hom_f, ModuleCat.id_apply, ModuleCat.id_apply]

omit [Algebra R K] in
/-- Restriction to stable submodules commutes with composition of horizontal maps. -/
@[simp, reassoc] theorem restrictToSubmoduleMap_comp {N P : FrobeniusModuleCat (τ : K →+* K)}
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    {L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier)}
    {L' : Submodule R ((ModuleCat.restrictScalars f).obj N.carrier)}
    {L'' : Submodule R ((ModuleCat.restrictScalars f).obj P.carrier)}
    {hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L}
    {hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L}
    {hF' : ∀ ⦃v : N.carrier⦄, v ∈ L' → N.frobenius v ∈ L'}
    {hFinv' : ∀ ⦃v : N.carrier⦄, v ∈ L' → N.frobeniusEquiv.symm v ∈ L'}
    {hF'' : ∀ ⦃v : P.carrier⦄, v ∈ L'' → P.frobenius v ∈ L''}
    {hFinv'' : ∀ ⦃v : P.carrier⦄, v ∈ L'' → P.frobeniusEquiv.symm v ∈ L''}
    (φ : M ⟶ N) (ψ : N ⟶ P) (hφ : ∀ ⦃v : M.carrier⦄, v ∈ L → φ.hom.f v ∈ L')
    (hψ : ∀ ⦃v : N.carrier⦄, v ∈ L' → ψ.hom.f v ∈ L'') :
    restrictToSubmoduleMap f hf (hF := hF) (hFinv := hFinv) (hF' := hF') (hFinv' := hFinv') φ hφ ≫
      restrictToSubmoduleMap f hf (hF' := hF'') (hFinv' := hFinv'') ψ hψ =
        restrictToSubmoduleMap f hf (φ ≫ ψ)
          (fun _ hv ↦ by simpa only [comp_hom_f, ModuleCat.comp_apply] using hψ (hφ hv)) := by
  apply hom_ext
  apply ConcreteCategory.ext_apply
  intro v
  apply Subtype.ext
  erw [comp_hom_f, ModuleCat.comp_apply, restrictToSubmoduleMap_val, restrictToSubmoduleMap_val,
    restrictToSubmoduleMap_val, comp_hom_f, ModuleCat.comp_apply]

variable (M) in
omit [Algebra R K] in
private def restrictToSubmoduleLift
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    (L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier))
    (hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L)
    (hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L) :
    M.restrictToSubmodule f hf L hF hFinv ⟶ (restrictScalars f hf).obj M :=
  let e : (ModuleCat.restrictScalars f).obj M.carrier ⟶ ((restrictScalars f hf).obj M).carrier :=
    (restrictScalarsCompForgetIso f hf).inv.app M
  let i := ModuleCat.ofHom (X := (M.restrictToSubmodule f hf L hF hFinv).carrier)
    (Y := (ModuleCat.restrictScalars f).obj M.carrier) L.subtype
  have hi (v : (M.restrictToSubmodule f hf L hF hFinv).carrier) : (i ≫ e) v = e v.val := by
    rw [ModuleCat.comp_apply]
    rfl
  homMkOfFrobenius (i ≫ e) fun v ↦
    (hi ((M.restrictToSubmodule f hf L hF hFinv).frobenius v)).trans <|
      (congrArg e (M.restrictToSubmodule_frobenius_val f hf L hF hFinv v)).trans <|
      (restrictScalarsCompForgetIso_inv_app_frobenius f hf M v.val).symm.trans <|
      congrArg ((restrictScalars f hf).obj M).frobenius (hi v).symm

variable (M) in
omit [Algebra R K] in
/-- The comparison from scalar extension of the restricted module to the original module,
obtained by transposing the inclusion of the stable submodule. -/
def restrictToSubmoduleComparison
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    (L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier))
    (hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L)
    (hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L) :
    (extendScalars f hf).obj (M.restrictToSubmodule f hf L hF hFinv) ⟶ M :=
  ((extendRestrictScalarsAdj f hf).homEquiv _ M).symm (M.restrictToSubmoduleLift f hf L hF hFinv)

variable (M) in
omit [Algebra R K] in
/-- The scalar extension comparison sends a pure tensor to scalar multiplication. -/
@[simp] theorem restrictToSubmoduleComparison_tmul
    (f : R →+* K) (hf : f.comp (ρ : R →+* R) = (τ : K →+* K).comp f)
    (L : Submodule R ((ModuleCat.restrictScalars f).obj M.carrier))
    (hF : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobenius v ∈ L)
    (hFinv : ∀ ⦃v : M.carrier⦄, v ∈ L → M.frobeniusEquiv.symm v ∈ L)
    (a : K) (v : (M.restrictToSubmodule f hf L hF hFinv).carrier) :
    (M.restrictToSubmoduleComparison f hf L hF hFinv).hom.f (a ⊗ₜ[R, f] v) = a • v.val := by
  let e := (restrictScalarsCompForgetIso f hf).app M
  let E := ((extendScalars f hf).obj (M.restrictToSubmodule f hf L hF hFinv)).carrier
  let tensor : E := (1 : K) ⊗ₜ[R, f] v
  let c := M.restrictToSubmoduleComparison f hf L hF hFinv
  have hv := extendRestrictScalarsAdj_homEquiv_symm_apply_one_tmul
    f hf _ M (M.restrictToSubmoduleLift f hf L hF hFinv) v
  have hlift : (M.restrictToSubmoduleLift f hf L hF hFinv).hom.f v = e.inv v.val := by
    unfold restrictToSubmoduleLift
    erw [homMkOfFrobenius_hom_f, ModuleCat.comp_apply]
  have hone : c.hom.f tensor = v.val :=
    hv.trans ((congrArg e.hom hlift).trans (e.inv_hom_id_apply _))
  exact (congrArg (fun x : E ↦ c.hom.f x)
    (ModuleCat.ExtendScalars.smul_one_tmul f a v).symm).trans <|
      (map_smul c.hom.f.hom a tensor).trans (congrArg (fun x : M.carrier ↦ a • x) hone)

end StableSubmodule

end TauCeti.FrobeniusModuleCat
