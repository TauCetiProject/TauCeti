/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace.Homogeneous
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.CongruenceLevel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Kernel
import TauCeti.Topology.Algebra.SymplecticGroup
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Stabilizers of points of the Siegel upper half space

The stabilizer in `Sp_{2g}(ℝ)` of the base point `i·1` of the Siegel upper half space `H_g` is the
compact group `Sp_{2g}(ℝ) ∩ O(2g) ≅ U(g)`
(`TauCeti.SiegelUpperHalfSpace.map_subtype_stabilizer_basePoint`).
Since `Sp_{2g}(ℝ)` acts transitively, every stabilizer is a conjugate of it, hence compact.
The integral symplectic group `Sp_{2g}(ℤ)` acts on `H_g` through its image in `Sp_{2g}(ℝ)`
(`Matrix.SymplecticGroup.map_intCast_smul`), and the integer matrices form a closed discrete
subset of the real matrix space; so the stabilizer of every point in `Sp_{2g}(ℤ)` is finite.

A finite subgroup of `GL_{2g}(ℤ)` injects into `GL_{2g}(ℤ/N)` for every `N ≥ 3` (Minkowski's lemma,
`Matrix.GeneralLinearGroup.injective_domRestrict_map_intCast`). Hence reduction modulo `N ≥ 3` is
injective on every stabilizer, and the principal congruence subgroup `Γ_g(N)` acts freely on
`H_g`. In the moduli interpretation, where the automorphisms of a principally polarized complex
torus over `H_g` preserving the polarization and a symplectic level-`N` structure are identified
with the stabilizers in `Γ_g(N)` (an identification not formalized here), this freeness says that
a level-`N` structure with `N ≥ 3` removes all automorphisms.

The bound `N ≥ 3` is sharp for `g ≥ 1`: at level two, `-1 ∈ Sp_{2g}(ℤ)` reduces to the identity
modulo `2` and acts trivially on `H_g`
(`TauCeti.SiegelUpperHalfSpace.smul_eq_self_of_coe_eq_neg_one`), so it fixes every point and lies
in `Γ_g(2)`; it is nontrivial exactly when `g ≥ 1`, and then `Γ_g(2)` does not act freely
(`TauCeti.SiegelUpperHalfSpace.not_isCancelSMul_Gamma_two`).

## Main results

* `TauCeti.SiegelUpperHalfSpace.isCompact_stabilizer`: the stabilizer of a point of `H_g` in
  `Sp_{2g}(ℝ)` is compact.
* `TauCeti.SiegelUpperHalfSpace.finite_stabilizer`: the stabilizer of a point of `H_g` in
  `Sp_{2g}(ℤ)` is finite.
* `TauCeti.SiegelUpperHalfSpace.injOn_map_stabilizer`: for `N ≥ 3`, reduction modulo `N` is
  injective on every stabilizer.
* `TauCeti.SiegelUpperHalfSpace.natCard_stabilizer_le`: for `N ≥ 3`, the stabilizer has at most
  `|Sp_{2g}(ℤ/N)|` elements.
* `TauCeti.SiegelUpperHalfSpace.eq_one_of_smul_eq_self_of_map_eq_one`,
  `TauCeti.SiegelUpperHalfSpace.eq_one_of_mem_Gamma_of_smul_eq_self`: for `N ≥ 3`, an element of
  `Γ_g(N)` fixing a point of `H_g` is the identity.
* `TauCeti.SiegelUpperHalfSpace.isCancelSMul_Gamma`: for `N ≥ 3`, `Γ_g(N)` acts freely on `H_g`,
  in the sense of Mathlib's `IsCancelSMul`.
* `TauCeti.SiegelUpperHalfSpace.exists_ne_one_map_two_eq_one_forall_smul_eq_self`: for `g ≥ 1`, at
  level two a nontrivial element of `Γ_g(2)` fixes every point.
* `TauCeti.SiegelUpperHalfSpace.not_isCancelSMul_Gamma_two`: for `g ≥ 1`, `Γ_g(2)` does not act
  freely on `H_g`.

## References

* G. van der Geer, *Siegel modular forms and their applications*, in *The 1-2-3 of Modular
  Forms* (2008), §§1–2.
* H. Klingen, *Introductory lectures on Siegel modular forms* (1990), Chapter I, §2.
* G. Faltings, C.-L. Chai, *Degeneration of abelian varieties* (1990), Chapter I, §6.
* H. Minkowski, *Zur Theorie der positiven quadratischen Formen*, J. Reine Angew. Math. 101 (1887),
  196–202.
-/

public section

open Matrix

namespace TauCeti

namespace SiegelUpperHalfSpace

variable {g : ℕ}

/-! ### Compactness of the real stabilizers -/

/-- **The stabilizer of the base point `i·1` in `Sp_{2g}(ℝ)` is compact**: inside `GL_{2g}(ℝ)` it
is `Sp_{2g}(ℝ) ∩ O(2g)`. -/
theorem isCompact_stabilizer_basePoint :
    IsCompact (MulAction.stabilizer (GLSymplectic (Fin g) ℝ)
      (basePoint : SiegelUpperHalfSpace g) : Set (GLSymplectic (Fin g) ℝ)) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, ← Subgroup.coe_subtype,
    ← Subgroup.coe_map, map_subtype_stabilizer_basePoint, Subgroup.coe_inf]
  exact Matrix.GeneralLinearGroup.isCompact_unitarySubgroup.inter_left
    (isClosed_GLSymplectic (Fin g) ℝ)

/-- **Stabilizers in `Sp_{2g}(ℝ)` are compact**: the stabilizer of `Ω = γ · i·1` is the conjugate
by `γ` of the compact stabilizer of `i·1`. -/
theorem isCompact_stabilizer (Ω : SiegelUpperHalfSpace g) :
    IsCompact (MulAction.stabilizer (GLSymplectic (Fin g) ℝ) Ω : Set (GLSymplectic (Fin g) ℝ)) := by
  obtain ⟨γ, rfl⟩ := exists_smul_basePoint_eq Ω
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, Subgroup.coe_map]
  exact isCompact_stabilizer_basePoint.image (IsTopologicalGroup.continuous_conj γ)

/-! ### Finiteness of the integral stabilizers -/

/-- **Stabilizers in `Sp_{2g}(ℤ)` are finite.** The real images of the elements fixing `Ω` lie in
the compact stabilizer of `Ω` in `Sp_{2g}(ℝ)`, and the integer matrices form a closed discrete
subset of the real ones, so only finitely many of them lie in a compact set. -/
instance finite_stabilizer (Ω : SiegelUpperHalfSpace g) :
    Finite (MulAction.stabilizer (symplecticGroup (Fin g) ℤ) Ω) := by
  -- The compact set of real matrices underlying the real stabilizer of `Ω`.
  set K : Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) :=
    (fun k : GLSymplectic (Fin g) ℝ ↦ ((k : GL (Fin g ⊕ Fin g) ℝ) :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)) ''
        (MulAction.stabilizer (GLSymplectic (Fin g) ℝ) Ω : Set (GLSymplectic (Fin g) ℝ))
  have hK : IsCompact K :=
    (isCompact_stabilizer Ω).image (Units.continuous_val.comp continuous_subtypeVal)
  -- Only finitely many integer matrices have real image in `K`.
  have hfin : {A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ | A.map ((↑) : ℤ → ℝ) ∈ K}.Finite :=
    (Real.isClosedEmbedding_intCast.matrix_map.isCompact_preimage hK).finite_of_discrete
  refine Set.Finite.to_subtype <|
    (hfin.preimage Subtype.val_injective.injOn).subset fun M hM ↦
      ⟨GLSymplectic.map (Fin g) (Int.castRingHom ℝ)
        ((GLSymplectic.mulEquivSymplecticGroup (Fin g) ℤ).symm M), ?_, ?_⟩
  · rwa [SetLike.mem_coe, MulAction.mem_stabilizer_iff, SymplecticGroup.map_intCast_smul]
  · exact GLSymplectic.coe_map_mulEquivSymplecticGroup_symm _ _ _ _

/-- The stabilizer of `Ω` in `Sp_{2g}(ℤ)`, read as a subgroup of `GL_{2g}(ℤ)`, is finite. -/
private theorem finite_map_stabilizer (Ω : SiegelUpperHalfSpace g) :
    Finite ((MulAction.stabilizer (symplecticGroup (Fin g) ℤ) Ω).map
      (GLSymplectic.ofSymplecticGroup (Fin g) ℤ)) :=
  Finite.of_surjective _ (MonoidHom.subgroupMap_surjective _ _)

/-! ### Level structures remove stabilizers -/

/-- **Reduction modulo `N ≥ 3` is injective on stabilizers.** Two elements of `Sp_{2g}(ℤ)` fixing
the same point of `H_g` and congruent modulo `N ≥ 3` are equal, since the stabilizer is a finite
subgroup of `GL_{2g}(ℤ)` (Minkowski's lemma). -/
theorem injOn_map_stabilizer {N : ℕ} (hN : 3 ≤ N) (Ω : SiegelUpperHalfSpace g) :
    Set.InjOn (fun M : symplecticGroup (Fin g) ℤ ↦
        (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map (Int.castRingHom (ZMod N)))
      (MulAction.stabilizer (symplecticGroup (Fin g) ℤ) Ω) := by
  intro M hM M' hM' h
  have := finite_map_stabilizer Ω
  have hinj := GeneralLinearGroup.injective_domRestrict_map_intCast hN
    ((MulAction.stabilizer (symplecticGroup (Fin g) ℤ) Ω).map
      (GLSymplectic.ofSymplecticGroup (Fin g) ℤ))
  refine GLSymplectic.ofSymplecticGroup_injective (Fin g) ℤ (congrArg Subtype.val (hinj (a₁ :=
    ⟨_, Subgroup.mem_map_of_mem _ hM⟩) (a₂ := ⟨_, Subgroup.mem_map_of_mem _ hM'⟩) ?_))
  refine Units.ext ?_
  simpa only [MonoidHom.domRestrict_apply, GLSymplectic.coe_map_ofSymplecticGroup] using h

/-- **A uniform bound on the stabilizers**: for `N ≥ 3`, the stabilizer of every point of `H_g` in
`Sp_{2g}(ℤ)` has at most `|Sp_{2g}(ℤ/N)|` elements, since reduction modulo `N` is injective on
it. -/
theorem natCard_stabilizer_le {N : ℕ} (hN : 3 ≤ N) (Ω : SiegelUpperHalfSpace g) :
    Nat.card (MulAction.stabilizer (symplecticGroup (Fin g) ℤ) Ω) ≤
      Nat.card (GLSymplectic (Fin g) (ZMod N)) := by
  have : NeZero N := ⟨by omega⟩
  refine Nat.card_le_card_of_injective (fun M ↦ GLSymplectic.map (Fin g) (Int.castRingHom (ZMod N))
    ((GLSymplectic.mulEquivSymplecticGroup (Fin g) ℤ).symm M)) fun M M' h ↦
      Subtype.ext (injOn_map_stabilizer hN Ω M.property M'.property ?_)
  simpa only [GLSymplectic.coe_map_mulEquivSymplecticGroup_symm] using
    congrArg (fun A : GLSymplectic (Fin g) (ZMod N) ↦
      ((A : GL (Fin g ⊕ Fin g) (ZMod N)) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (ZMod N))) h

/-- **`Γ_g(N)`, `N ≥ 3`, acts freely on `H_g`**: an element of `Sp_{2g}(ℤ)` congruent to the
identity modulo `N ≥ 3` that fixes a point of the Siegel upper half space is the identity. -/
theorem eq_one_of_smul_eq_self_of_map_eq_one {N : ℕ} (hN : 3 ≤ N)
    {M : symplecticGroup (Fin g) ℤ} {Ω : SiegelUpperHalfSpace g} (hM : M • Ω = Ω)
    (hred : (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map (Int.castRingHom (ZMod N)) = 1) :
    M = 1 :=
  injOn_map_stabilizer hN Ω hM (MulAction.mem_stabilizer_iff.2 (one_smul _ Ω)) <| by
    simpa [Matrix.map_one] using hred

/-- **`Γ_g(N)`, `N ≥ 3`, acts freely on `H_g`**, stated for the principal congruence subgroup
`TauCeti.GLSymplectic.Gamma` at reduction modulo `N`. -/
theorem eq_one_of_mem_Gamma_of_smul_eq_self {N : ℕ} (hN : 3 ≤ N)
    {M : GLSymplectic (Fin g) ℤ} (hM : M ∈ GLSymplectic.Gamma (Fin g) (Int.castRingHom (ZMod N)))
    {Ω : SiegelUpperHalfSpace g} (h : M • Ω = Ω) :
    M = 1 := by
  rw [GLSymplectic.mem_Gamma_iff, ← GLSymplectic.coe_mulEquivSymplecticGroup] at hM
  rw [← mulEquivSymplecticGroup_smul] at h
  refine (GLSymplectic.mulEquivSymplecticGroup (Fin g) ℤ).injective ?_
  rw [map_one]
  exact eq_one_of_smul_eq_self_of_map_eq_one hN h hM

/-- **`Γ_g(N)`, `N ≥ 3`, acts freely on `H_g`**, as Mathlib's `IsCancelSMul` for the action of the
principal congruence subgroup `TauCeti.GLSymplectic.Gamma`. -/
theorem isCancelSMul_Gamma {N : ℕ} (hN : 3 ≤ N) :
    IsCancelSMul (GLSymplectic.Gamma (Fin g) (Int.castRingHom (ZMod N)))
      (SiegelUpperHalfSpace g) :=
  isCancelSMul_iff_eq_one_of_smul_eq.2 fun M _ h ↦
    Subtype.ext (eq_one_of_mem_Gamma_of_smul_eq_self hN M.property h)

/-! ### Level two -/

/-- **The level-two exception.** For `g ≥ 1`, the element `-1 ≠ 1` of `Sp_{2g}(ℤ)` reduces to the
identity modulo `2` and fixes every point of `H_g`. So `Γ_g(2)` does not act freely, and the bound
`3 ≤ N` in `TauCeti.SiegelUpperHalfSpace.eq_one_of_smul_eq_self_of_map_eq_one` is sharp. -/
theorem exists_ne_one_map_two_eq_one_forall_smul_eq_self [NeZero g] :
    ∃ M : symplecticGroup (Fin g) ℤ, M ≠ 1 ∧
      (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map (Int.castRingHom (ZMod 2)) = 1 ∧
        ∀ Ω : SiegelUpperHalfSpace g, M • Ω = Ω := by
  refine ⟨⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩, fun h ↦ ?_, ?_,
    smul_eq_self_of_coe_eq_neg_one rfl⟩
  · have := congrFun (congrFun (congrArg Subtype.val h) (Sum.inl 0)) (Sum.inl 0)
    simp at this
  · rw [Subtype.coe_mk, Matrix.map_neg _ (map_neg _), Matrix.map_one _ (map_zero _) (map_one _),
      ← neg_one_smul (ZMod 2), CharTwo.neg_one_eq_one, one_smul]

/-- **`Γ_g(2)` does not act freely on `H_g`** for `g ≥ 1`, in the sense of Mathlib's
`IsCancelSMul`: the element `-1` of `Γ_g(2)` fixes every point. So the bound `3 ≤ N` in
`TauCeti.SiegelUpperHalfSpace.isCancelSMul_Gamma` is sharp. -/
theorem not_isCancelSMul_Gamma_two [NeZero g] :
    ¬ IsCancelSMul (GLSymplectic.Gamma (Fin g) (Int.castRingHom (ZMod 2)))
      (SiegelUpperHalfSpace g) := fun h ↦ by
  obtain ⟨M, hM1, hM2, hfix⟩ := exists_ne_one_map_two_eq_one_forall_smul_eq_self (g := g)
  have hmem : (GLSymplectic.mulEquivSymplecticGroup (Fin g) ℤ).symm M ∈
      GLSymplectic.Gamma (Fin g) (Int.castRingHom (ZMod 2)) := by
    rwa [GLSymplectic.mem_Gamma_iff, GLSymplectic.coe_mulEquivSymplecticGroup_symm_apply,
      GLSymplectic.coe_ofSymplecticGroup]
  refine hM1 ((GLSymplectic.mulEquivSymplecticGroup (Fin g) ℤ).symm.injective ?_)
  rw [map_one]
  refine congrArg Subtype.val
    (isCancelSMul_iff_eq_one_of_smul_eq.1 h ⟨_, hmem⟩ basePoint ?_)
  rw [Subgroup.mk_smul, ← mulEquivSymplecticGroup_smul, MulEquiv.apply_symm_apply, hfix]

end SiegelUpperHalfSpace

end TauCeti
