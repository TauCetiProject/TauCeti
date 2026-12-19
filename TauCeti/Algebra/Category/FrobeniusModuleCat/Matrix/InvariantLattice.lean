/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.InvariantLattice
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Category
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Operations

/-!
# The matrix criterion for invariant lattices

An invariant lattice is a full lattice preserved by the Frobenius and its inverse.
Over a principal ideal domain it has a basis, in which the system matrix and its inverse
are integral. Conversely, an invertible integral system matrix preserves the integral span
of its basis. The matrix criterion gives preservation under direct sums, tensor products and
duals.

We use `Module.Basis.extendOfIsFullLattice` to pass from a lattice basis to a basis over
the fraction field.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Function Matrix Module MonoidalCategory
open scoped Kronecker ModuleCat.Algebra

universe u

namespace TauCeti.FrobeniusModuleCat

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K : Type u} [Field K] {τ : K ≃+* K}
variable {R : Type u} [CommRing R] [Algebra R K] {M N : FrobeniusModuleCat (τ : K →+* K)}

section Matrix

variable {ρ : R ≃+* R}
variable (hρ : Semiconj (algebraMap R K) ρ τ)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

include hρ in
/-- In a basis of a full invariant lattice, the system matrix comes from an invertible matrix
over the lattice ring. -/
theorem exists_systemMatrix_eq_map_of_invariant (L : Submodule R M.carrier) [L.IsFullLattice K]
    (hF : Set.MapsTo M.frobenius L L) (hFinv : Set.MapsTo M.frobeniusEquiv.symm L L)
    (b : Basis ι R L) :
    ∃ B : GL ι R, M.systemMatrix (b.extendOfIsFullLattice K) =
      GeneralLinearGroup.map (algebraMap R K) B := by
  let F := M.restrictFrobeniusEquiv hρ L hF hFinv
  let : IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap (ρ : R →+* R)
      (ModuleCat.of R L) (ModuleCat.of R L)).symm F.toLinearMap) :=
    (ModuleCat.isIso_extendScalarsHomEquivSemilinearMap_symm_iff ρ _).mpr F.bijective
  let P := ofFrobenius (ModuleCat.of R L) F.toLinearMap
  let B := P.systemMatrix b
  refine ⟨B, (M.systemMatrix_eq_iff _ _).mpr fun j ↦ ?_⟩
  have hb : F (b j) = ∑ i, (B⁻¹).val i j • b i :=
    (DFunLike.congr_fun (frobenius_ofFrobenius (ModuleCat.of R L) F.toLinearMap) (b j)).symm.trans
      (P.frobenius_basis b j)
  calc
    M.frobenius (b.extendOfIsFullLattice K j) = (F (b j) : M.carrier) := by
      simp only [Basis.extendOfIsFullLattice_apply, F, coe_restrictFrobeniusEquiv_apply]
    _ = _ := by
      rw [hb, Submodule.coe_sum, ← map_inv]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [GeneralLinearGroup.map_apply, algebraMap_smul, Basis.extendOfIsFullLattice_apply,
        Submodule.coe_smul]

/-- The semilinear matrix action on vectors with integral coordinates is the action of the
integral matrix on their coordinates over the smaller ring. -/
private theorem repr_frobenius_of_systemMatrix_eq_map (hρ : Semiconj (algebraMap R K) ρ τ)
    (b : Basis ι K M.carrier)
    (B : GL ι R) (hB : M.systemMatrix b = GeneralLinearGroup.map (algebraMap R K) B)
    (x : M.carrier) (v : ι → R)
    (hv : (b.repr x : ι → K) = algebraMap R K ∘ v) :
    (b.repr (M.frobenius x) : ι → K) = algebraMap R K ∘
      ((B⁻¹).val *ᵥ (ρ ∘ v)) := by
  have hs : (τ : K →+* K) ∘ (algebraMap R K ∘ v) = algebraMap R K ∘ (ρ ∘ v) :=
    funext fun i ↦ (hρ (v i)).symm
  rw [repr_frobenius, hB, hv, hs, ← map_inv]
  exact funext fun i ↦ (RingHom.map_mulVec (algebraMap R K) (B⁻¹).val (ρ ∘ v) i).symm

include hρ in
/-- When the system matrix is invertible over `R`, the `R`-span of the ambient basis
is preserved by the forward and inverse Frobenius. -/
theorem invariant_span_of_systemMatrix_eq_map [FaithfulSMul R K]
    (b : Basis ι K M.carrier) (B : GL ι R)
    (hB : M.systemMatrix b = GeneralLinearGroup.map (algebraMap R K) B) :
    Set.MapsTo M.frobenius (Submodule.span R (Set.range b)) (Submodule.span R (Set.range b)) ∧
      Set.MapsTo M.frobeniusEquiv.symm (Submodule.span R (Set.range b))
        (Submodule.span R (Set.range b)) := by
  have : IsDomain R := IsDomain.of_faithfulSMul R K
  constructor
  · intro x hx
    choose v hv using (b.mem_span_iff_repr_mem R x).mp hx
    have hc := repr_frobenius_of_systemMatrix_eq_map hρ b B hB x v (funext fun i ↦ (hv i).symm)
    exact (b.mem_span_iff_repr_mem R _).mpr fun i ↦ ⟨_, (congrFun hc i).symm⟩
  · intro x hx
    choose v hv using (b.mem_span_iff_repr_mem R x).mp hx
    let w : ι → R := ρ.symm ∘ (B.val *ᵥ v)
    let y := b.equivFun.symm (algebraMap R K ∘ w)
    have hy : (b.repr y : ι → K) = algebraMap R K ∘ w := b.equivFun.apply_symm_apply _
    have hc := repr_frobenius_of_systemMatrix_eq_map hρ b B hB y w hy
    have hw : (ρ : R → R) ∘ w = B.val *ᵥ v := funext fun i ↦ ρ.apply_symm_apply _
    have heq : M.frobenius y = x := b.equivFun.injective <| by
      rw [hw, mulVec_mulVec, Units.inv_mul, one_mulVec] at hc
      exact hc.trans (funext fun i ↦ hv i)
    rw [← heq, frobeniusEquiv_symm_frobenius]
    exact (b.mem_span_iff_repr_mem R y).mpr fun i ↦ ⟨_, (congrFun hy i).symm⟩

include hρ in
/-- A system matrix in a finite basis that is invertible over `R` gives a full invariant
lattice. Both the matrix and its inverse have coefficients in `R`. -/
theorem hasInvariantLattice_of_systemMatrix_eq_map [FaithfulSMul R K]
    (b : Basis ι K M.carrier) (B : GL ι R)
    (hB : M.systemMatrix b = GeneralLinearGroup.map (algebraMap R K) B) :
    M.HasInvariantLattice R :=
  hasInvariantLattice_iff.mpr
    ⟨Submodule.span R (Set.range b), inferInstance, invariant_span_of_systemMatrix_eq_map hρ b B hB⟩

include hρ in
/-- Over a PID, having a full invariant lattice is equivalent to admitting a basis in
which the system matrix is invertible over the coefficient ring. -/
theorem hasInvariantLattice_iff_exists_systemMatrix_eq_map [IsPrincipalIdealRing R]
    [IsFractionRing R K] (b₀ : Basis ι K M.carrier) :
    M.HasInvariantLattice R ↔ ∃ (b : Basis ι K M.carrier) (B : GL ι R),
      M.systemMatrix b = GeneralLinearGroup.map (algebraMap R K) B := by
  have : IsDomain R := IsDomain.of_faithfulSMul R K
  constructor
  · intro hM
    obtain ⟨L, hL, hF, hFinv⟩ := hasInvariantLattice_iff.mp hM
    have := Submodule.IsLattice.free K L
    have := Submodule.IsLattice.finite K L
    have hdim := (Submodule.IsFullLattice.finrank_eq K L).trans (finrank_eq_card_basis b₀)
    let b := (Module.finBasis R L).reindex
      ((finCongr hdim).trans (Fintype.equivFin ι).symm)
    obtain ⟨B, hB⟩ := exists_systemMatrix_eq_map_of_invariant hρ L hF hFinv b
    exact ⟨b.extendOfIsFullLattice K, B, hB⟩
  · rintro ⟨b, B, hB⟩
    exact hasInvariantLattice_of_systemMatrix_eq_map hρ b B hB

end Matrix

section Operations

variable [IsFractionRing R K] {ρ : R ≃+* R}
  (hρ : Semiconj (algebraMap R K) ρ τ)

include hρ in
/-- The tensor unit has an invariant lattice in its standard basis. -/
theorem HasInvariantLattice.tensorUnit :
    (𝟙_ (FrobeniusModuleCat (τ : K →+* K))).HasInvariantLattice R := by
  refine hasInvariantLattice_of_systemMatrix_eq_map hρ
    (Module.Basis.singleton Unit K) (1 : GL Unit _) ?_
  rw [map_one]
  exact systemMatrix_tensorUnit (σ := (τ : K →+* K))

variable [IsPrincipalIdealRing R]

include hρ in
/-- An invariant lattice provides integral coordinates indexed by the dimension of the module. -/
theorem HasInvariantLattice.exists_systemMatrix_eq_map (hM : M.HasInvariantLattice R) :
    ∃ (b : Basis (Fin (finrank K M.carrier)) K M.carrier)
      (A : GL (Fin (finrank K M.carrier)) R),
      M.systemMatrix b = GeneralLinearGroup.map (algebraMap R K) A :=
  have := hM.finiteDimensional
  (hasInvariantLattice_iff_exists_systemMatrix_eq_map hρ (Module.finBasis K M.carrier)).mp hM

include hρ in
/-- Invariant lattices are preserved by direct sums of difference modules. -/
theorem HasInvariantLattice.biprod (hM : M.HasInvariantLattice R)
    (hN : N.HasInvariantLattice R) : (M ⊞ N).HasInvariantLattice R := by
  obtain ⟨b, A, hA⟩ := hM.exists_systemMatrix_eq_map hρ
  obtain ⟨c, B, hB⟩ := hN.exists_systemMatrix_eq_map hρ
  refine hasInvariantLattice_of_systemMatrix_eq_map hρ (biprodBasis b c)
    (TauCeti.fromBlocksGL (A, B)) (Units.ext ?_)
  rw [coe_systemMatrix_biprod, hA, hB]
  ext (i | i) (j | j) <;> simp [TauCeti.coe_fromBlocksGL]

include hρ in
/-- Invariant lattices are preserved by tensor products of difference modules. -/
theorem HasInvariantLattice.tensor (hM : M.HasInvariantLattice R)
    (hN : N.HasInvariantLattice R) : (M ⊗ N).HasInvariantLattice R := by
  obtain ⟨b, A, hA⟩ := hM.exists_systemMatrix_eq_map hρ
  obtain ⟨c, B, hB⟩ := hN.exists_systemMatrix_eq_map hρ
  refine hasInvariantLattice_of_systemMatrix_eq_map hρ (b.tensorProduct c)
    (GeneralLinearGroup.kronecker A B) (Units.ext ?_)
  rw [coe_systemMatrix_tensorObj, hA, hB]
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [GeneralLinearGroup.kronecker, kroneckerMap_apply]

include hρ in
/-- A difference module's dual has an invariant lattice when the original module does. -/
theorem HasInvariantLattice.dual (hM : M.HasInvariantLattice R) :
    letI := hM.finiteDimensional
    M.dual.HasInvariantLattice R := by
  have := hM.finiteDimensional
  obtain ⟨b, A, hA⟩ := hM.exists_systemMatrix_eq_map hρ
  refine hasInvariantLattice_of_systemMatrix_eq_map hρ b.dualBasis
    (GeneralLinearGroup.inverseTranspose A) (Units.ext ?_)
  rw [coe_systemMatrix_dual, hA, ← map_inv]
  ext i j
  simp only [transpose_apply, GeneralLinearGroup.coe_inverseTranspose,
    GeneralLinearGroup.map_apply]

end Operations

end TauCeti.FrobeniusModuleCat

namespace TauCeti.MatrixDifferenceSystem

variable {R K : Type u} [CommRing R] [IsPrincipalIdealRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {ρ : R ≃+* R} {τ : K ≃+* K}

/-- The realization of a matrix system has a full invariant lattice exactly when a gauge
makes the system matrix invertible over the coefficient ring. -/
theorem hasInvariantLattice_toFrobeniusModule_iff (A : MatrixDifferenceSystem (τ : K →+* K))
    (hρ : Semiconj (algebraMap R K) ρ τ) :
    A.toFrobeniusModule.HasInvariantLattice R ↔
      ∃ (G : GL (Fin A.size) K) (B : GL (Fin A.size) R),
        (A.gauge G).matrix = GeneralLinearGroup.map (algebraMap R K) B := by
  let b₀ : Basis (Fin A.size) K A.toFrobeniusModule.carrier := Pi.basisFun K _
  constructor
  · intro h
    obtain ⟨b, B, hB⟩ :=
      (A.toFrobeniusModule.hasInvariantLattice_iff_exists_systemMatrix_eq_map hρ b₀).mp h
    let G : GL (Fin A.size) K :=
      ⟨b.toMatrix b₀, b₀.toMatrix b, b.toMatrix_mul_toMatrix_flip b₀,
        b₀.toMatrix_mul_toMatrix_flip b⟩
    refine ⟨G, B, Units.ext ?_⟩
    have hg := FrobeniusModuleCat.basis_toMatrix_map_mul_systemMatrix_mul_basis_toMatrix b₀ b
    -- The old coordinates use the standard basis of the realization.
    have hA : A.toFrobeniusModule.systemMatrix b₀ = A.matrix := A.systemMatrix_toFrobeniusModule
    rw [hA, hB] at hg
    have hG : (GeneralLinearGroup.map (τ : K →+* K) G).val =
        (b.toMatrix b₀).map (τ : K →+* K) :=
      Matrix.ext fun i j ↦ GeneralLinearGroup.map_apply _ i j G
    have hGauge : (GeneralLinearGroup.map (τ : K →+* K) G * A.matrix * G⁻¹).val =
        (b.toMatrix b₀).map (τ : K →+* K) * A.matrix.val * b₀.toMatrix b := by
      simp only [Units.val_mul, hG, G, Units.inv_mk]
    rw [gauge_matrix, hGauge]
    exact hg
  · rintro ⟨G, B, hB⟩
    have h : (A.gauge G).toFrobeniusModule.HasInvariantLattice R :=
      FrobeniusModuleCat.hasInvariantLattice_of_systemMatrix_eq_map hρ (Pi.basisFun K _) B
        ((A.gauge G).systemMatrix_toFrobeniusModule.trans hB)
    let e := (realization (τ : K →+* K)).mapIso (A.gaugeIso G)
    exact (FrobeniusModuleCat.hasInvariantLattice_iff_of_iso e).mpr h

end TauCeti.MatrixDifferenceSystem
