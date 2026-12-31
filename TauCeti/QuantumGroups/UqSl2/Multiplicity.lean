/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.LocallyFinite
public import TauCeti.LinearAlgebra.Pi


/-!
# Hom spaces and endomorphism algebras of `U_q(sl₂)`-modules

At a generic parameter `q` (nonzero and not a root of unity), a locally finite `UqSl2 q`-module
`V` is canonically `⨁_(m,ε) L_m^ε ⊗ Hom_U(L_m^ε, V)`, by evaluation
(`TauCeti.UqSl2.ladderModuleTensorHomEquiv`). The multiplicity space `Hom_U(L_m^ε, V)` of the
signed ladder module `L_m^ε` carries all the information about maps out of `V`: a
`UqSl2 q`-linear map `g : V → W` is determined by, and can be prescribed through, the linear maps
`φ ↦ g ∘ φ` it induces between multiplicity spaces. This file records the two classical
consequences.

* The commutant of `UqSl2 q` on `V` is a product of full endomorphism algebras,
  `End_U(V) ≃ ∏_(m,ε) End_ℂ(Hom_U(L_m^ε, V))`, for any locally finite `V`, with no
  finite-dimensionality assumption on `V` or its multiplicity spaces. When the multiplicity
  spaces are finite-dimensional, for instance when `V` is, this reads
  `End_U(V) ≃ ∏_(m,ε) M_a(ℂ)`, where `a = dim Hom_U(L_m^ε, V)` is the multiplicity of `L_m^ε` in
  `V`; for finite-dimensional `V` only finitely many factors are nonzero.
* For finite-dimensional `V`, and `W` finite-dimensional or more generally with finite-dimensional
  multiplicity spaces where the source multiplicity is nonzero,
  `dim Hom_U(V, W) = ∑_(m,ε) dim Hom_U(L_m^ε, V) · dim Hom_U(L_m^ε, W)`.

Both are the specializations of the general statements for a semisimple module whose simple
submodules have scalar endomorphisms, `TauCeti.endAlgEquivPiEnd`,
`TauCeti.nonempty_end_algEquiv_pi_matrix` and `TauCeti.finrank_linearMap_eq_finsum`, to the
complete list of finite-dimensional simple `UqSl2 q`-modules supplied by the classification.

## Main results

* `TauCeti.UqSl2.linearMapEquivPiLinearMapLadderModule`: maps out of a locally finite module are
  families of linear maps between signed ladder multiplicity spaces.
* `TauCeti.UqSl2.endAlgEquivPiEndLadderModule`: at a generic parameter, the endomorphism
  algebra of a locally finite module is the product of the endomorphism algebras of its
  multiplicity spaces.
* `TauCeti.UqSl2.nonempty_end_algEquiv_pi_matrix_ladderModule`: at a generic parameter, the
  endomorphism algebra of a locally finite module with finite-dimensional multiplicity spaces is a
  product of full matrix algebras whose sizes are the multiplicities.
* `TauCeti.UqSl2.finrank_linearMap_eq_finsum_ladderModule`: at a generic parameter and for
  finite-dimensional `V`, the Hom dimension is the sum over `(m, ε)` of the products of the
  multiplicities of the signed ladder module `L_m^ε` in `V` and in `W`; target multiplicities
  need only be finite where the source multiplicity is nonzero.

## References

* A. Virelizier, *Quantum groups*, Section 3, for the finite-dimensional representation theory of
  `U_q(sl₂)` at a generic parameter.
* C. W. Curtis and I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*,
  §25, for the endomorphism algebra of a semisimple module.
-/

public section

namespace TauCeti.UqSl2

variable {q : ℂ} [Fact (q ≠ 0)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (UqSl2 q) V] [IsScalarTower ℂ (UqSl2 q) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [Module (UqSl2 q) W] [IsScalarTower ℂ (UqSl2 q) W]

/-- At a generic parameter, postcomposition identifies maps out of a locally finite module
with families of linear maps between its signed ladder multiplicity spaces. The target `W` is
arbitrary, and the multiplicity spaces may be infinite-dimensional. -/
noncomputable def linearMapEquivPiLinearMapLadderModule (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V] :
    (V →ₗ[UqSl2 q] W) ≃ₗ[ℂ] Π p : ℕ × ℤˣ,
      (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) →ₗ[ℂ]
        (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W) :=
  have := isSemisimpleModule_of_isLocallyFiniteModule hq (V := V)
  have (p : ℕ × ℤˣ) :=
    LadderModule.isSimpleModule (m := p.1) (ε := p.2)
      (quantumFactorial_ne_zero hq _)
  linearMapEquivPiLinearMap ℂ (fun p : ℕ × ℤˣ => LadderModule q p.1 p.2)
    (fun _ => (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ).2)
    (fun _ _ => LadderModule.eq_of_nonempty_linearEquiv hq)
    (fun N _ => exists_linearEquiv_ladderModule_of_isLocallyFiniteModule hq (V := N))

/-- `linearMapEquivPiLinearMapLadderModule` acts by postcomposition on each multiplicity space. -/
@[simp]
-- Avoid indexing on the projections `p.1` and `p.2` in the type of the multiplicity-space map,
-- which `simp` reduces for an explicit label `(m, ε)`.
theorem linearMapEquivPiLinearMapLadderModule_apply (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V] (g : V →ₗ[UqSl2 q] W) (p : ℕ × ℤˣ)
    (φ : LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) :
    DFunLike.coe (F := no_index _) (α := no_index _)
      (linearMapEquivPiLinearMapLadderModule hq g p) φ = g ∘ₗ φ := by
  simp [linearMapEquivPiLinearMapLadderModule]

/-- The map prescribed by `T` on multiplicity spaces sends `φ v` to `T (m, ε) φ v`. -/
@[simp]
theorem linearMapEquivPiLinearMapLadderModule_symm_apply_apply (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V]
    (T : Π p : ℕ × ℤˣ, (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) →ₗ[ℂ]
      (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W)) {m : ℕ} {ε : ℤˣ}
    (φ : LadderModule q m ε →ₗ[UqSl2 q] V) (v : LadderModule q m ε) :
    (linearMapEquivPiLinearMapLadderModule hq).symm T (φ v) = T (m, ε) φ v := by
  have := isSemisimpleModule_of_isLocallyFiniteModule hq (V := V)
  have (p : ℕ × ℤˣ) :=
    LadderModule.isSimpleModule (m := p.1) (ε := p.2)
      (quantumFactorial_ne_zero hq _)
  exact linearMapEquivPiLinearMap_symm_apply_apply ℂ
    (fun p : ℕ × ℤˣ => LadderModule q p.1 p.2)
    (fun _ => (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ).2)
    (fun _ _ => LadderModule.eq_of_nonempty_linearEquiv hq)
    (fun N _ => exists_linearEquiv_ladderModule_of_isLocallyFiniteModule hq (V := N)) T
    (j := (m, ε)) φ v

/-- **The commutant of a locally finite module.** At a generic parameter, postcomposition
identifies the endomorphism algebra of a locally finite `UqSl2 q`-module `V` with the product over
`(m, ε)` of the full endomorphism algebras of the multiplicity spaces `Hom_U(L_m^ε, V)`. These may
be infinite-dimensional. -/
noncomputable def endAlgEquivPiEndLadderModule (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V] :
    Module.End (UqSl2 q) V ≃ₐ[ℂ]
      Π p : ℕ × ℤˣ, Module.End ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) :=
  .ofLinearEquiv (linearMapEquivPiLinearMapLadderModule (V := V) (W := V) hq)
    fun _ _ => by ext; simp

/-- `endAlgEquivPiEndLadderModule` sends an endomorphism `g` to postcomposition by `g` on every
multiplicity space. -/
@[simp]
-- Avoid indexing on the projections `p.1` and `p.2` in the type of the multiplicity-space map,
-- which `simp` reduces for an explicit label `(m, ε)`.
theorem endAlgEquivPiEndLadderModule_apply (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V] (g : Module.End (UqSl2 q) V) (p : ℕ × ℤˣ)
    (φ : LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) :
    DFunLike.coe (F := no_index _) (α := no_index _)
      (endAlgEquivPiEndLadderModule hq g p) φ = g ∘ₗ φ := by
  simpa only [endAlgEquivPiEndLadderModule, AlgEquiv.ofLinearEquiv_apply] using
    linearMapEquivPiLinearMapLadderModule_apply hq g p φ

/-- The endomorphism with prescribed action `T` on the multiplicity spaces sends the value `φ v`
of `φ : L_m^ε → V` to `T (m, ε) φ v`. -/
@[simp]
theorem endAlgEquivPiEndLadderModule_symm_apply_apply (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V]
    (T : Π p : ℕ × ℤˣ, Module.End ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V)) {m : ℕ} {ε : ℤˣ}
    (φ : LadderModule q m ε →ₗ[UqSl2 q] V) (v : LadderModule q m ε) :
    (endAlgEquivPiEndLadderModule hq).symm T (φ v) = T (m, ε) φ v :=
  linearMapEquivPiLinearMapLadderModule_symm_apply_apply hq T φ v

/-- **The endomorphism algebra with finite multiplicities.** At a generic parameter, the
endomorphism algebra of a locally finite `UqSl2 q`-module `V` with finite-dimensional
multiplicity spaces, for instance a finite-dimensional one, is the product over `(m, ε)` of the
full matrix algebras `M_a(ℂ)`, where `a = dim Hom_U(L_m^ε, V)` is the multiplicity of `L_m^ε`
in `V`. If `V` is finite-dimensional, all but finitely many factors are the zero ring. -/
theorem nonempty_end_algEquiv_pi_matrix_ladderModule (hq : IsGenericQuantumParameter q)
    [IsLocallyFiniteModule ℂ (UqSl2 q) V]
    [∀ p : ℕ × ℤˣ, FiniteDimensional ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V)] :
    Nonempty (Module.End (UqSl2 q) V ≃ₐ[ℂ] Π p : ℕ × ℤˣ,
      Matrix (Fin (Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V)))
        (Fin (Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V))) ℂ) := by
  have := isSemisimpleModule_of_isLocallyFiniteModule hq (V := V)
  have (p : ℕ × ℤˣ) :=
    LadderModule.isSimpleModule (m := p.1) (ε := p.2)
      (quantumFactorial_ne_zero hq _)
  exact nonempty_end_algEquiv_pi_matrix ℂ (fun p : ℕ × ℤˣ => LadderModule q p.1 p.2)
    (fun _ => (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ).2)
    (fun _ _ => LadderModule.eq_of_nonempty_linearEquiv hq)
    (fun N _ => exists_linearEquiv_ladderModule_of_isLocallyFiniteModule hq (V := N))

/-- At a generic parameter and for finite-dimensional `V`, the dimension of `Hom_U(V, W)`
is the finite-support sum of the products of signed ladder multiplicities. Target multiplicities
need be finite-dimensional only where the source multiplicity is nonzero; `W` may be infinite. -/
theorem finrank_linearMap_eq_finsum_ladderModule (hq : IsGenericQuantumParameter q)
    [FiniteDimensional ℂ V]
    (hW : ∀ p : ℕ × ℤˣ,
      Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) ≠ 0 →
      FiniteDimensional ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W)) :
    Module.finrank ℂ (V →ₗ[UqSl2 q] W) =
      ∑ᶠ p : ℕ × ℤˣ, Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) *
        Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W) := by
  have := isSemisimpleModule_of_finiteDimensional hq (V := V)
  have (p : ℕ × ℤˣ) :=
    LadderModule.isSimpleModule (m := p.1) (ε := p.2)
      (quantumFactorial_ne_zero hq _)
  exact finrank_linearMap_eq_finsum ℂ (fun p : ℕ × ℤˣ => LadderModule q p.1 p.2)
    (fun _ => (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ).2)
    (fun _ _ => LadderModule.eq_of_nonempty_linearEquiv hq)
    (fun N _ => exists_linearEquiv_ladderModule_of_isLocallyFiniteModule hq (V := N)) hW

end TauCeti.UqSl2

namespace TauCeti.UqSl2

variable {q : ℂ} [Fact (q ≠ 0)]
  {V : Type*} [AddCommMonoid V] [Module ℂ V] [Module (UqSl2 q) V]
  [IsScalarTower ℂ (UqSl2 q) V]
  {W : Type*} [AddCommMonoid W] [Module ℂ W] [Module (UqSl2 q) W]
  [IsScalarTower ℂ (UqSl2 q) W]

/-- A complex module's additive group is determined by its scalar action. -/
local instance (priority := 100) {M : Type*} [AddCommMonoid M] [Module ℂ M] : AddCommGroup M :=
  Module.addCommMonoidToAddCommGroup ℂ

variable (V)

/-- The canonical finite set of signed ladder labels occurring with positive multiplicity. -/
noncomputable def ladderSupport (hq : IsGenericQuantumParameter q) [FiniteDimensional ℂ V] :
    Finset (ℕ × ℤˣ) := by
  classical
  have (p : ℕ × ℤˣ) := LadderModule.isSimpleModule
    (q := q) (m := p.1) (ε := p.2) (quantumFactorial_ne_zero hq _)
  have : IsNoetherian (UqSl2 q) V := isNoetherian_of_tower ℂ inferInstance
  have hf := TauCeti.finite_setOf_nontrivial_linearMap (UqSl2 q) V
    (fun p : ℕ × ℤˣ => LadderModule q p.1 p.2)
    (fun _ _ => LadderModule.eq_of_nonempty_linearEquiv hq)
  have hs : {p : ℕ × ℤˣ | 0 < Module.finrank ℂ
      (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V)}.Finite :=
    hf.subset (fun _ hp => Module.nontrivial_of_finrank_pos (R := ℂ) hp)
  exact hs.toFinset

/-- Membership in the signed support is exactly positivity of the Hom-space multiplicity. -/
@[simp]
theorem mem_ladderSupport (hq : IsGenericQuantumParameter q) [FiniteDimensional ℂ V]
    (p : ℕ × ℤˣ) :
    p ∈ ladderSupport V hq ↔ 0 < Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) := by
  classical
  simp [ladderSupport]

/-- The broad Hom formula is a finite sum over the actual nonzero signed support. -/
theorem finrank_linearMap_eq_sum_ladderSupport (hq : IsGenericQuantumParameter q)
    [FiniteDimensional ℂ V]
    (hW : ∀ p : ℕ × ℤˣ,
      Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) ≠ 0 →
      FiniteDimensional ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W)) :
    Module.finrank ℂ (V →ₗ[UqSl2 q] W) =
      ∑ p ∈ ladderSupport V hq,
        Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) *
          Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] W) := by
  classical
  rw [finrank_linearMap_eq_finsum_ladderModule hq hW]
  apply finsum_eq_sum_of_support_subset
  intro p hp
  exact (mem_ladderSupport V hq p).mpr
    (Nat.pos_of_ne_zero (mul_ne_zero_iff.mp hp).1)

/-- The endomorphism algebra is the product of matrix blocks indexed by its signed support. -/
theorem nonempty_end_algEquiv_pi_matrix_ladderSupport (hq : IsGenericQuantumParameter q)
    [FiniteDimensional ℂ V] :
    Nonempty (Module.End (UqSl2 q) V ≃ₐ[ℂ] Π p : ladderSupport V hq,
      Matrix (Fin (Module.finrank ℂ (LadderModule q p.val.1 p.val.2 →ₗ[UqSl2 q] V)))
        (Fin (Module.finrank ℂ (LadderModule q p.val.1 p.val.2 →ₗ[UqSl2 q] V))) ℂ) := by
  classical
  obtain ⟨e⟩ := nonempty_end_algEquiv_pi_matrix_ladderModule (V := V) hq
  let A (p : ℕ × ℤˣ) := Matrix
    (Fin (Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V)))
    (Fin (Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V))) ℂ
  have hsub (p : ℕ × ℤˣ) (_ : p ∈ Set.univ) (hp : p ∉ ladderSupport V hq) :
      Subsingleton (A p) := by
    have hz : Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) = 0 :=
      Nat.eq_zero_of_not_pos (fun hpos => hp ((mem_ladderSupport V hq p).mpr hpos))
    simp only [A, hz]
    infer_instance
  let r := (LinearEquiv.piCongrLeft ℂ A (Equiv.Set.univ _)).symm ≪≫ₗ
    LinearEquiv.piRestrictOfSubsingleton ℂ A (Set.subset_univ ↑(ladderSupport V hq)) hsub
  have hr (x : Π p, A p) (i : ladderSupport V hq) : r x i = x i.val := by
    exact LinearEquiv.piRestrictOfSubsingleton_apply ℂ A
      (Set.subset_univ ↑(ladderSupport V hq)) hsub
      ((LinearEquiv.piCongrLeft ℂ A (Equiv.Set.univ _)).symm x) i
  exact ⟨e.trans (AlgEquiv.ofLinearEquiv r fun _ _ => by
    funext i
    simp only [hr, Pi.mul_apply])⟩

/-- Singleton signed support of multiplicity `n` gives one full `n`-by-`n` matrix block. -/
theorem nonempty_end_algEquiv_matrix_of_ladderSupport_eq_singleton
    (hq : IsGenericQuantumParameter q) [FiniteDimensional ℂ V] (p : ℕ × ℤˣ) (n : ℕ)
    (hsupport : ladderSupport V hq = {p})
    (hmult : Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) = n) :
    Nonempty (Module.End (UqSl2 q) V ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) := by
  classical
  let : Unique (ladderSupport V hq) := by rw [hsupport]; infer_instance
  have ha (i : ladderSupport V hq) :
      Module.finrank ℂ (LadderModule q i.val.1 i.val.2 →ₗ[UqSl2 q] V) = n := by
    have hi : i.val = p := by simpa [hsupport] using i.property
    exact (congrArg (fun j : ℕ × ℤˣ =>
      Module.finrank ℂ (LadderModule q j.1 j.2 →ₗ[UqSl2 q] V)) hi).trans hmult
  obtain ⟨e⟩ := nonempty_end_algEquiv_pi_matrix_ladderSupport V hq
  let factors := AlgEquiv.piCongrRight fun i : ladderSupport V hq =>
    Matrix.reindexAlgEquiv ℂ ℂ (finCongr (ha i))
  exact ⟨e.trans (factors.trans
    (AlgEquiv.funUnique ℂ (ladderSupport V hq) (Matrix (Fin n) (Fin n) ℂ)))⟩

/-- A zero module has empty signed ladder support. -/
@[simp]
theorem ladderSupport_eq_empty_of_subsingleton (hq : IsGenericQuantumParameter q)
    [Subsingleton V] : ladderSupport V hq = ∅ := by
  classical
  ext p
  constructor
  · intro hp
    have hz : Module.finrank ℂ (LadderModule q p.1 p.2 →ₗ[UqSl2 q] V) = 0 :=
      Module.finrank_zero_of_subsingleton
    exact ((Nat.ne_of_gt ((mem_ladderSupport V hq p).mp hp)) hz).elim
  · simp

end TauCeti.UqSl2
