/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.AwayFromLevel
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Adjoint
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Interpolation
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Adjoint
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Commute
import TauCeti.RepresentationTheory.WeightSpace
import TauCeti.Topology.Algebra.Group.DoubleCoset
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ValuationSubring

/-!
# Split Hecke operators in the Hecke algebra away from the level

Let `E` be a CM field, `G_f = U(1_n)(𝔸_f)`, `w i` a family of chosen finite places and `K_H` the
level they cut out (`TauCeti.residueLevel`). A finite place `v` is *split off the level*
(`TauCeti.IsSplitOffLevel`) if `conj v ≠ v` and neither `v` nor `conj v` is a chosen place.

For such `v`, the Hecke operator `T_{v,j}` (`Representation.splitHeckeOperator`) is the sum of
the translates over the cosets of `GL_n(𝒪_v)` in its double coset: one element of the group
algebra of the elements of `G_f` trivial at the chosen places and their conjugates. Setting
`T_{v,j} = 0` at the other places, the *eigenpart* of an eigensystem `p` is the joint eigenspace on
which every `T_{v,j}` acts by `p (v, j)` (`TauCeti.eigenPart`).

## Main results

* `TauCeti.IsSplitOffLevel.restrict_splitHeckeOperator_mem_heckeAlgebraAwayFromLevel`: for every
  `j`, the restrictions of `T_{v,j}` to the `K_H`-fixed vectors of a family of representations
  lie in the simultaneous Hecke algebra `Subgroup.heckeAlgebraAwayFromLevel`.
* `TauCeti.iSupIndep_eigenPart`, `TauCeti.finite_setOf_eigenPart_ne_bot`: the eigenparts are
  independent, and only finitely many are nonzero on a finite-dimensional space.
* `TauCeti.iSup_eigenPart_eq_top`: the eigenparts span a finite-dimensional level space of a
  representation preserving a definite sesquilinear form.
* `TauCeti.exists_heckeAlgebraAwayFromLevel_apply_eigenPart_eq_ite`: a common projector onto an
  eigenpart, vanishing on finitely many other eigenparts.

## Attribution

Adapted from `New.Data.IsSplitOffLevel`, `New.Data.principalHeckeSplit_mem_heckeAlgebra`,
`New.Data.heckeOperator`, `New.Data.eigenPart`, `New.Data.iSupIndep_eigenPart`,
`New.Data.iSup_eigenPart_eq_top` and `New.Data.exists_hecke_proj_eigenPart` in
`grh/src/New/Spanning/Multiplicities/HeckeEigensystems.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField HeckeRing.GLn Representation
open Module

namespace TauCeti

open finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {σ : Type*}

/-- A finite place `v` is **split off the level** of the chosen places `w i` if it differs from its
conjugate and neither `v` nor its conjugate is a chosen place. -/
structure IsSplitOffLevel (w : σ → HeightOneSpectrum (𝓞 E)) (v : HeightOneSpectrum (𝓞 E)) :
    Prop where
  /-- The place `v` is split. -/
  conjPlace_ne : v.conjPlace ≠ v
  /-- The place `v` is not a chosen place. -/
  notMem_range : v ∉ Set.range w
  /-- The conjugate of `v` is not a chosen place. -/
  conjPlace_notMem_range : v.conjPlace ∉ Set.range w

namespace IsSplitOffLevel

variable {w : σ → HeightOneSpectrum (𝓞 E)} {v : HeightOneSpectrum (𝓞 E)}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The pair `{v, conj v}` avoids the chosen places and their conjugates. -/
theorem pair_subset_compl (hv : IsSplitOffLevel w v) :
    ({v, v.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) ⊆ (⋃ i, {w i, (w i).conjPlace})ᶜ := by
  intro u hu hu'
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hi
  rcases hu with rfl | rfl <;> rcases hi with h | h
  · exact hv.notMem_range ⟨i, h.symm⟩
  · exact hv.conjPlace_notMem_range ⟨i, by rw [h, conjPlace_conjPlace]⟩
  · exact hv.conjPlace_notMem_range ⟨i, h.symm⟩
  · exact hv.notMem_range ⟨i, by simpa using (congrArg conjPlace h).symm⟩

/-- The spherical subgroup `K_v` lies in every level cut out at the chosen places. -/
theorem sphericalSubgroup_le_residueLevel (hv : IsSplitOffLevel w v)
    (H : Subgroup (∀ i, GL ι (IsLocalRing.ResidueField ((w i).adicCompletionIntegers E)))) :
    sphericalSubgroup E ι v hv.conjPlace_ne ≤ residueLevel E ι w H := by
  rw [sphericalSubgroup_eq]
  refine (inf_le_inf_left _ (supportedOn_mono ?_)).trans inf_supportedOn_compl_le_residueLevel
  exact hv.pair_subset_compl.trans <| Set.compl_subset_compl.mpr fun _ ⟨i, hi⟩ ↦
    Set.mem_iUnion.mpr ⟨i, Or.inl hi.symm⟩

/-- The vectors fixed by a level cut out at the chosen places are spherical at `v`. -/
theorem mem_splitSphericalVectors (hv : IsSplitOffLevel w v) {A W : Type*} [CommRing A]
    [AddCommGroup W] [Module A W] {ρ : Representation A (finiteAdelicUnitaryGroup E ι) W}
    {H : Subgroup (∀ i, GL ι (IsLocalRing.ResidueField ((w i).adicCompletionIntegers E)))} {x : W}
    (hx : x ∈ invariants (ρ.comp (residueLevel E ι w H).subtype)) :
    x ∈ ρ.splitSphericalVectors v hv.conjPlace_ne :=
  (mem_splitSphericalVectors_iff _).mpr fun g hg ↦
    (mem_invariants _ _).mp hx ⟨g, hv.sphericalSubgroup_le_residueLevel H hg⟩

variable {n : ℕ}
  {H : Subgroup (∀ i, GL (Fin n) (IsLocalRing.ResidueField ((w i).adicCompletionIntegers E)))}
  {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

/-- **`T_{v,j}` preserves the vectors fixed by the level** cut out at the chosen places. -/
theorem splitHeckeOperator_mem_invariants (hv : IsSplitOffLevel w v)
    (ρ : Representation R (finiteAdelicUnitaryGroup E (Fin n)) W) (j : ℕ) {x : W}
    (hx : x ∈ invariants (ρ.comp (residueLevel E (Fin n) w H).subtype)) :
    ρ.splitHeckeOperator v hv.conjPlace_ne j x ∈
      invariants (ρ.comp (residueLevel E (Fin n) w H).subtype) := by
  have hx' : x ∈ weightSpace (ρ.comp (residueLevel E (Fin n) w H).subtype) 1 :=
    mem_weightSpace_comp_subgroup_subtype_one_iff.mpr fun g hg ↦ (mem_invariants _ _).mp hx ⟨g, hg⟩
  have h := splitHeckeOperator_apply_mem_weightSpace hv.conjPlace_ne
    (hv.mem_splitSphericalVectors hx)
    ((residueLevel_le_integralAdelicUnitaryGroup E _ w H).trans
      (integralAdelicUnitaryGroup_le_integralOn _)) hx' j
  exact (mem_invariants _ _).mpr fun g ↦
    mem_weightSpace_comp_subgroup_subtype_one_iff.mp h g g.property

omit [IsCMField E] in
/-- The double coset of `g` under `GL_n(𝒪_v)` is a finite union of left cosets. -/
private theorem finite_support_indicator (g : GL (Fin n) (v.adicCompletion E)) :
    (Function.support fun q : GL (Fin n) (v.adicCompletion E) ⧸
        integralGL (v.adicCompletionIntegers E) (v.adicCompletion E) (Fin n) ↦
      (DoubleCoset.doubleCoset g
        (integralGL (v.adicCompletionIntegers E) (v.adicCompletion E) (Fin n) : Set _)
        (integralGL (v.adicCompletionIntegers E) (v.adicCompletion E) (Fin n))).indicator
          (1 : GL (Fin n) (v.adicCompletion E) → R) q.out).Finite :=
  QuotientGroup.finite_support_indicator_doubleCoset
    (Valued.isOpen_range_generalLinearGroup_map_valuationSubring _)
    (Valued.isCompact_range_generalLinearGroup_map_valuationSubring _) g

/-- The sum of the translates over the cosets of `GL_n(𝒪_v)` in `GL_n(𝒪_v) g GL_n(𝒪_v)`, as an
element of the group algebra of the elements trivial at the chosen places and their conjugates. -/
private noncomputable def doubleCosetSum (hv : IsSplitOffLevel w v)
    (g : GL (Fin n) (v.adicCompletion E)) :
    MonoidAlgebra R (supportedOn E (Fin n) (⋃ i, {w i, (w i).conjPlace})ᶜ) :=
  ∑ q ∈ (finite_support_indicator (R := R) g).toFinset,
    MonoidAlgebra.single ⟨_, supportedOn_mono hv.pair_subset_compl
      (ofSplitPlace_mem_supportedOn hv.conjPlace_ne q.out)⟩
      ((DoubleCoset.doubleCoset g
        (integralGL (v.adicCompletionIntegers E) (v.adicCompletion E) (Fin n) : Set _)
        (integralGL (v.adicCompletionIntegers E) (v.adicCompletion E) (Fin n))).indicator 1 q.out)

/-- The coset sum acts as `T_{v,j}` in every representation, on all vectors. -/
private theorem asAlgebraHom_doubleCosetSum (hv : IsSplitOffLevel w v)
    {ϖ : v.adicCompletionIntegers E} {π : (v.adicCompletion E)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap _ (v.adicCompletion E) ϖ = π) (j : ℕ)
    (ρ : Representation R (finiteAdelicUnitaryGroup E (Fin n)) W) :
    ρ.asAlgebraHom (MonoidAlgebra.mapDomainAlgHom R R
      (supportedOn E (Fin n) (⋃ i, {w i, (w i).conjPlace})ᶜ).subtype
        (doubleCosetSum hv (minusculeDiag π n j))) =
      ρ.splitHeckeOperator v hv.conjPlace_ne j := by
  rw [splitHeckeOperator_eq _ _ hϖ hπ, doubleCosetOperator_def,
    heckeOperator_eq_sum (finite_support_indicator _)]
  simp [doubleCosetSum, map_sum, asAlgebraHom_single]

variable {κ : Type*} {V : κ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)]

/-- **`T_{v,j}` lies in the Hecke algebra away from the level.** For every `j`, one spherical
element supported on the elements trivial at the chosen places and their conjugates acts as
`T_{v,j}` on the vectors fixed by the level in every member of a family of representations. -/
theorem restrict_splitHeckeOperator_mem_heckeAlgebraAwayFromLevel (hv : IsSplitOffLevel w v)
    (ρ : ∀ k, Representation R (finiteAdelicUnitaryGroup E (Fin n)) (V k)) (j : ℕ) :
    (fun k ↦ ((ρ k).splitHeckeOperator v hv.conjPlace_ne j).restrict
        fun _ ↦ hv.splitHeckeOperator_mem_invariants (H := H) (ρ k) j) ∈
      (residueLevel E (Fin n) w H).heckeAlgebraAwayFromLevel
        (supportedOn E (Fin n) (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers E)
  let π := Units.mk0 (algebraMap _ (v.adicCompletion E) ϖ)
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hϖ.ne_zero)
  refine Subgroup.mem_heckeAlgebraAwayFromLevel_iff.mpr ⟨⟨doubleCosetSum hv (minusculeDiag π n j),
    ?_⟩, fun k ↦ LinearMap.ext fun x ↦ Subtype.ext ?_⟩
  · refine Subgroup.mem_sphericalSubalgebra_iff_forall.mpr fun _ _ _ ρ' x hx ↦ ?_
    rw [asAlgebraHom_doubleCosetSum hv hϖ rfl]
    exact hv.splitHeckeOperator_mem_invariants ρ' j hx
  · rw [Subgroup.coe_sphericalAction_apply, asAlgebraHom_doubleCosetSum hv hϖ rfl]
    rfl

/-- The conjugate of a place split off the level is split off the level. -/
protected theorem conjPlace (hv : IsSplitOffLevel w v) : IsSplitOffLevel w v.conjPlace :=
  ⟨conjPlace_conjPlace_ne hv.conjPlace_ne, hv.conjPlace_notMem_range,
    by simpa using hv.notMem_range⟩

end IsSplitOffLevel

variable {w : σ → HeightOneSpectrum (𝓞 E)} {n : ℕ}
  (H : Subgroup (∀ i, GL (Fin n) (IsLocalRing.ResidueField ((w i).adicCompletionIntegers E))))
  {R : Type*} [CommRing R] {κ : Type*} {V : κ → Type*} [∀ k, AddCommGroup (V k)]
  [∀ k, Module R (V k)] (ρ : ∀ k, Representation R (finiteAdelicUnitaryGroup E (Fin n)) (V k))

open scoped Classical in
/-- The Hecke operator `T_x` of a pair `x = (v, j)` in the Hecke algebra away from the level:
`T_{v,j}` if `v` is split off the level, and `0` otherwise. -/
noncomputable def heckeAwayFromLevel (x : HeightOneSpectrum (𝓞 E) × ℕ) :
    (residueLevel E (Fin n) w H).heckeAlgebraAwayFromLevel
      (supportedOn E (Fin n) (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ :=
  if hx : IsSplitOffLevel w x.1 then
    ⟨_, hx.restrict_splitHeckeOperator_mem_heckeAlgebraAwayFromLevel ρ x.2⟩ else 0

variable {H ρ} in
/-- At a place split off the level, `T_{(v, j)}` acts as `T_{v,j}`. -/
theorem coe_heckeAwayFromLevel_apply {v : HeightOneSpectrum (𝓞 E)} (hv : IsSplitOffLevel w v)
    (j : ℕ) (k : κ) (y : invariants ((ρ k).comp (residueLevel E (Fin n) w H).subtype)) :
    ((heckeAwayFromLevel H ρ (v, j)).val k y : V k) =
      (ρ k).splitHeckeOperator v hv.conjPlace_ne j y := by
  simp [heckeAwayFromLevel, hv]

/-- The operators `T_x` commute. -/
theorem commute_heckeAwayFromLevel (v u : HeightOneSpectrum (𝓞 E)) (i j : ℕ) :
    Commute (heckeAwayFromLevel H ρ (v, i)) (heckeAwayFromLevel H ρ (u, j)) := by
  by_cases hv : IsSplitOffLevel w v
  · by_cases hu : IsSplitOffLevel w u
    · refine Subtype.ext (funext fun k ↦ LinearMap.ext fun z ↦ Subtype.ext ?_)
      simpa [coe_heckeAwayFromLevel_apply hv, coe_heckeAwayFromLevel_apply hu] using
        splitHeckeOperator_apply_splitHeckeOperator_apply_comm hv.conjPlace_ne hu.conjPlace_ne
          (hv.mem_splitSphericalVectors z.property) i j
    · simp [heckeAwayFromLevel, hu]
  · simp [heckeAwayFromLevel, hv]

/-- The **eigenpart** of an eigensystem `p` on the `k`-th level space: the vectors on which every
`T_x` acts by the scalar `p x`. -/
noncomputable def eigenPart (k : κ) (p : HeightOneSpectrum (𝓞 E) × ℕ → R) :
    Submodule R (invariants ((ρ k).comp (residueLevel E (Fin n) w H).subtype)) :=
  ⨅ x, ((heckeAwayFromLevel H ρ x).val k).eigenspace (p x)

variable {H ρ} in
/-- A vector lies in the eigenpart of `p` exactly when every `T_x` multiplies it by `p x`. -/
theorem mem_eigenPart_iff {k : κ} {p : HeightOneSpectrum (𝓞 E) × ℕ → R}
    {y : invariants ((ρ k).comp (residueLevel E (Fin n) w H).subtype)} :
    y ∈ eigenPart H ρ k p ↔ ∀ x, (heckeAwayFromLevel H ρ x).val k y = p x • y := by
  simp only [eigenPart, Submodule.mem_iInf, End.mem_eigenspace_iff]

section Field

variable {𝕜 : Type*} [Field 𝕜] {V : κ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module 𝕜 (V k)]
  (ρ : ∀ k, Representation 𝕜 (finiteAdelicUnitaryGroup E (Fin n)) (V k))

/-- The eigenparts are independent. -/
theorem iSupIndep_eigenPart (k : κ) : iSupIndep (eigenPart H ρ k) :=
  iSupIndep.iInf _ fun _ ↦ End.eigenspaces_iSupIndep _

/-- On a finite-dimensional level space only finitely many eigenparts are nonzero. -/
theorem finite_setOf_eigenPart_ne_bot (k : κ)
    [FiniteDimensional 𝕜 (invariants ((ρ k).comp (residueLevel E (Fin n) w H).subtype))] :
    {p | eigenPart H ρ k p ≠ ⊥}.Finite :=
  Submodule.finite_ne_bot_of_iSupIndep (iSupIndep_eigenPart H ρ k)

/-- **The eigenparts span** a finite-dimensional level space over an algebraically closed field if
the representation preserves a sesquilinear form `B` with `B y y = 0` only for `y = 0`: the adjoint
of `T_{(v, j)}` is `T_{(conj v, j)}`. -/
theorem iSup_eigenPart_eq_top [StarRing 𝕜] [IsAlgClosed 𝕜] (k : κ)
    [FiniteDimensional 𝕜 (invariants ((ρ k).comp (residueLevel E (Fin n) w H).subtype))]
    (B : V k →ₗ⋆[𝕜] V k →ₗ[𝕜] 𝕜) (hB : ∀ y, B y y = 0 → y = 0)
    (hρ : ∀ g x y, B (ρ k g x) (ρ k g y) = B x y) :
    ⨆ p, eigenPart H ρ k p = ⊤ := by
  let L := invariants ((ρ k).comp (residueLevel E (Fin n) w H).subtype)
  let T (x : HeightOneSpectrum (𝓞 E) × ℕ) := (heckeAwayFromLevel H ρ x).val k
  refine iSup_iInf_eigenspace_eq_top_of_adjoint (B := (B.comp L.subtype).compl₂ L.subtype) T
    (fun x ↦ T (x.1.conjPlace, x.2)) ?_
    (fun ⟨v, j⟩ y z ↦ ?_) (fun x y _ ↦ congrFun (congrArg Subtype.val
      (commute_heckeAwayFromLevel H ρ x.1 y.1 x.2 y.2).eq) k)
    (fun x ↦ congrFun (congrArg Subtype.val (commute_heckeAwayFromLevel H ρ _ _ _ _).eq) k)
  · exact fun y hy ↦ Subtype.ext (hB y hy)
  by_cases hv : IsSplitOffLevel w v
  · simpa [T, coe_heckeAwayFromLevel_apply hv, coe_heckeAwayFromLevel_apply hv.conjPlace] using
      splitHeckeOperator_adjoint hv.conjPlace_ne B j (hv.mem_splitSphericalVectors y.property)
        (hv.mem_splitSphericalVectors z.property) fun g ↦ hρ _
  · have hv' : ¬IsSplitOffLevel w v.conjPlace := fun h ↦ hv (by simpa using h.conjPlace)
    simp [T, heckeAwayFromLevel, hv, hv']

open scoped Classical in
/-- **A common projector onto an eigenpart.** For an eigensystem `q` and a finite set `F` of
eigensystems, one element of the Hecke algebra away from the level is, on every level space of the
family, the identity on the eigenpart of `q` and zero on the eigenpart of every `d ∈ F`, `d ≠ q`. -/
theorem exists_heckeAlgebraAwayFromLevel_apply_eigenPart_eq_ite
    (q : HeightOneSpectrum (𝓞 E) × ℕ → 𝕜) (F : Finset (HeightOneSpectrum (𝓞 E) × ℕ → 𝕜)) :
    ∃ T : (residueLevel E (Fin n) w H).heckeAlgebraAwayFromLevel
      (supportedOn E (Fin n) (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ,
      ∀ k, ∀ d ∈ insert q F, ∀ y ∈ eigenPart H ρ k d, T.val k y = if d = q then y else 0 := by
  obtain ⟨T, -, hT⟩ := exists_mem_adjoin_apply_eq_smul_of_mem_iInf_eigenspace
    (heckeAwayFromLevel H ρ) (insert q F) fun d ↦ if d.val = q then 1 else 0
  refine ⟨T, fun k d hd y hy ↦ ?_⟩
  have h := hT ((Pi.evalAlgHom 𝕜 _ k).comp (Subalgebra.val _)) ⟨d, hd⟩ hy
  split_ifs at h ⊢ <;> simpa using h

end Field

end TauCeti
