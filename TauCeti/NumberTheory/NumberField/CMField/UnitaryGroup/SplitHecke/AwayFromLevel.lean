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
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Split Hecke operators in the Hecke algebra away from the level

Let `E` be a CM field, `w i` chosen finite places and `K_H` the level they cut out
(`TauCeti.residueLevel`). At a place `v` *split off the level* (`TauCeti.IsSplitOffLevel`: split,
with neither `v` nor `conj v` chosen), the Hecke operator `T_{v,j}`
(`Representation.splitHeckeOperator`) lies in the Hecke algebra away from the level. Setting
`T_{v,j} = 0` at the other places, the *eigenpart* of an eigensystem `p` is the joint eigenspace on
which every `T_{v,j}` acts by `p (v, j)` (`TauCeti.splitHeckeEigenPart`).

## Main results

* `TauCeti.IsSplitOffLevel.restrict_splitHeckeOperator_mem_heckeAlgebraAwayFromLevel`: for every
  `j`, the restrictions of `T_{v,j}` to the `K_H`-fixed vectors of a family of representations
  lie in the simultaneous Hecke algebra `Subgroup.heckeAlgebraAwayFromLevel`.
* `TauCeti.iSupIndep_splitHeckeEigenPart`, `TauCeti.finite_setOf_splitHeckeEigenPart_ne_bot`:
  over a domain, on a torsion-free level space the eigenparts are independent, and only finitely
  many are nonzero if the level space is moreover noetherian.
* `TauCeti.iSup_inf_splitHeckeEigenPart_eq`, `TauCeti.iSup_splitHeckeEigenPart_eq_top`: over an
  algebraically closed field, the eigenparts decompose any finite-dimensional Hecke-stable
  subspace (in particular, the whole level space) of a representation preserving a sesquilinear
  form anisotropic on it.
* `TauCeti.exists_heckeAlgebraAwayFromLevel_apply_splitHeckeEigenPart_eq_ite`: an element of the
  Hecke algebra that is the identity on the eigenpart of `q` and zero on the eigenpart of every
  `d ∈ F` with `d ≠ q`.

## Attribution

Adapted from `New.Data.IsSplitOffLevel`, `New.Data.principalHeckeSplit_mem_heckeAlgebra`,
`New.Data.heckeOperator`, `New.Data.eigenPart`, `New.Data.iSupIndep_eigenPart`,
`New.Data.finite_setOf_inf_eigenPart_ne_bot`, `New.Data.iSup_eigenPart_eq_top` and
`New.Data.exists_hecke_proj_eigenPart` in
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

/-- The vectors fixed by a level cut out at the chosen places are spherical at `v`. -/
theorem mem_splitSphericalVectors (hv : IsSplitOffLevel w v) {A W : Type*} [CommRing A]
    [AddCommGroup W] [Module A W] {ρ : Representation A (finiteAdelicUnitaryGroup E ι) W}
    {H : Subgroup (∀ i, GL ι (IsLocalRing.ResidueField ((w i).adicCompletionIntegers E)))} {x : W}
    (hx : x ∈ invariants (ρ.comp (residueLevel E ι w H).subtype)) :
    x ∈ ρ.splitSphericalVectors v hv.conjPlace_ne :=
  weightSpace_le_splitSphericalVectors _ hv.notMem_range hv.conjPlace_notMem_range <|
    mem_weightSpace_comp_subgroup_subtype_one_iff.mpr fun g hg ↦
      (mem_invariants _ _).mp hx ⟨g, inf_supportedOn_compl_le_residueLevel hg⟩

variable {n : ℕ}
  {H : Subgroup (∀ i, GL (Fin n) (IsLocalRing.ResidueField ((w i).adicCompletionIntegers E)))}
  {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

/-- **`T_{v,j}` preserves the vectors fixed by the level** cut out at the chosen places. -/
theorem splitHeckeOperator_apply_mem_invariants (hv : IsSplitOffLevel w v)
    (ρ : Representation R (finiteAdelicUnitaryGroup E (Fin n)) W) (j : ℕ) {x : W}
    (hx : x ∈ invariants (ρ.comp (residueLevel E (Fin n) w H).subtype)) :
    ρ.splitHeckeOperator v hv.conjPlace_ne j x ∈
      invariants (ρ.comp (residueLevel E (Fin n) w H).subtype) := by
  rw [← weightSpace_one]
  exact splitHeckeOperator_apply_mem_weightSpace hv.conjPlace_ne (hv.mem_splitSphericalVectors hx)
    ((residueLevel_le_integralAdelicUnitaryGroup E _ w H).trans
      (integralAdelicUnitaryGroup_le_integralOn _)) (by rwa [weightSpace_one]) j

/-- The coset sum of `GL_n(𝒪_v) g GL_n(𝒪_v)`, in the group algebra away from the chosen places. -/
private noncomputable def doubleCosetSum (hv : IsSplitOffLevel w v)
    (g : GL (Fin n) (v.adicCompletion E)) :
    MonoidAlgebra R (supportedOn E (Fin n) (⋃ i, {w i, (w i).conjPlace})ᶜ) :=
  ∑ q ∈ (v.finite_support_indicator_doubleCoset_integralGL (B := R) g).toFinset,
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
    heckeOperator_eq_sum (v.finite_support_indicator_doubleCoset_integralGL _)]
  simp [doubleCosetSum, map_sum, asAlgebraHom_single]

variable {κ : Type*} {V : κ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)]

/-- **`T_{v,j}` lies in the Hecke algebra away from the level**: one spherical element trivial at
the chosen places and their conjugates acts as `T_{v,j}` on every level space of the family. -/
theorem restrict_splitHeckeOperator_mem_heckeAlgebraAwayFromLevel (hv : IsSplitOffLevel w v)
    (ρ : ∀ k, Representation R (finiteAdelicUnitaryGroup E (Fin n)) (V k)) (j : ℕ) :
    (fun k ↦ ((ρ k).splitHeckeOperator v hv.conjPlace_ne j).restrict
        fun _ ↦ hv.splitHeckeOperator_apply_mem_invariants (H := H) (ρ k) j) ∈
      (residueLevel E (Fin n) w H).heckeAlgebraAwayFromLevel
        (supportedOn E (Fin n) (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit
    (v.adicCompletionIntegers E) (v.adicCompletion E)
  refine Subgroup.mem_heckeAlgebraAwayFromLevel_iff.mpr ⟨⟨doubleCosetSum hv (minusculeDiag π n j),
    ?_⟩, fun k ↦ LinearMap.ext fun x ↦ Subtype.ext ?_⟩
  · refine Subgroup.mem_sphericalSubalgebra_iff_forall.mpr fun _ _ _ ρ' x hx ↦ ?_
    rw [asAlgebraHom_doubleCosetSum hv hϖ hπ]
    exact hv.splitHeckeOperator_apply_mem_invariants ρ' j hx
  · rw [Subgroup.coe_sphericalAction_apply, asAlgebraHom_doubleCosetSum hv hϖ hπ,
      LinearMap.coe_restrict_apply]

/-- The conjugate of a place split off the level is split off the level. -/
protected theorem conjPlace (hv : IsSplitOffLevel w v) : IsSplitOffLevel w v.conjPlace :=
  ⟨conjPlace_conjPlace_ne hv.conjPlace_ne, hv.conjPlace_notMem_range,
    by simpa using hv.notMem_range⟩

end IsSplitOffLevel

/-- A place is split off the level exactly when its conjugate is. -/
@[simp]
theorem isSplitOffLevel_conjPlace_iff {w : σ → HeightOneSpectrum (𝓞 E)}
    {v : HeightOneSpectrum (𝓞 E)} : IsSplitOffLevel w v.conjPlace ↔ IsSplitOffLevel w v :=
  ⟨fun h ↦ by simpa using h.conjPlace, IsSplitOffLevel.conjPlace⟩

variable {w : σ → HeightOneSpectrum (𝓞 E)} {n : ℕ}
  (H : Subgroup (∀ i, GL (Fin n) (IsLocalRing.ResidueField ((w i).adicCompletionIntegers E))))
  {R : Type*} [CommRing R] {κ : Type*} {V : κ → Type*} [∀ k, AddCommGroup (V k)]
  [∀ k, Module R (V k)] (ρ : ∀ k, Representation R (finiteAdelicUnitaryGroup E (Fin n)) (V k))

open scoped Classical in
/-- The Hecke operator `T_x` of a pair `x = (v, j)` in the Hecke algebra away from the level:
`T_{v,j}` if `v` is split off the level, and `0` otherwise. -/
noncomputable def splitHeckeAwayFromLevel (x : HeightOneSpectrum (𝓞 E) × ℕ) :
    (residueLevel E (Fin n) w H).heckeAlgebraAwayFromLevel
      (supportedOn E (Fin n) (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ :=
  if hx : IsSplitOffLevel w x.1 then
    ⟨_, hx.restrict_splitHeckeOperator_mem_heckeAlgebraAwayFromLevel ρ x.2⟩ else 0

variable {H ρ} in
/-- At a place split off the level, `T_{(v, j)}` acts as `T_{v,j}`. -/
@[simp]
theorem coe_splitHeckeAwayFromLevel_apply {v : HeightOneSpectrum (𝓞 E)} (hv : IsSplitOffLevel w v)
    (j : ℕ) (k : κ) (y : invariants ((ρ k).comp (residueLevel E (Fin n) w H).subtype)) :
    ((splitHeckeAwayFromLevel H ρ (v, j)).val k y : V k) =
      (ρ k).splitHeckeOperator v hv.conjPlace_ne j y := by
  simp [splitHeckeAwayFromLevel, hv]

variable {H ρ} in
/-- Away from the places split off the level, `T_{(v, j)} = 0`. -/
@[simp]
theorem splitHeckeAwayFromLevel_eq_zero_of_not_isSplitOffLevel {v : HeightOneSpectrum (𝓞 E)}
    (hv : ¬IsSplitOffLevel w v) (j : ℕ) : splitHeckeAwayFromLevel H ρ (v, j) = 0 :=
  by simp [splitHeckeAwayFromLevel, hv]

/-- The operators `T_x` commute. -/
theorem commute_splitHeckeAwayFromLevel :
    ∀ x y, Commute (splitHeckeAwayFromLevel H ρ x) (splitHeckeAwayFromLevel H ρ y)
  | (v, i), (u, j) => by
    by_cases hv : IsSplitOffLevel w v
    · by_cases hu : IsSplitOffLevel w u
      · refine Subtype.ext (funext fun k ↦ LinearMap.ext fun z ↦ Subtype.ext ?_)
        simpa [coe_splitHeckeAwayFromLevel_apply hv, coe_splitHeckeAwayFromLevel_apply hu] using
          splitHeckeOperator_apply_splitHeckeOperator_apply_comm hv.conjPlace_ne hu.conjPlace_ne
            (hv.mem_splitSphericalVectors z.property) i j
      · simp [splitHeckeAwayFromLevel_eq_zero_of_not_isSplitOffLevel hu]
    · simp [splitHeckeAwayFromLevel_eq_zero_of_not_isSplitOffLevel hv]

/-- The operators `T_x` commute on each level space. -/
theorem commute_splitHeckeAwayFromLevel_val (x y : HeightOneSpectrum (𝓞 E) × ℕ) (k : κ) :
    Commute ((splitHeckeAwayFromLevel H ρ x).val k) ((splitHeckeAwayFromLevel H ρ y).val k) :=
  congrFun (congrArg Subtype.val (commute_splitHeckeAwayFromLevel H ρ x y).eq) k

/-- For any `G_f`-invariant pairing `B` between two representations in the family, the split Hecke
operator at `(v, r)` is adjoint to the one at `(v.conjPlace, r)` on the level spaces. -/
theorem splitHeckeAwayFromLevel_adjoint {Z : Type*} [AddCommMonoid Z] [Module R Z]
    {τ : R →+* R} {k k' : κ} (B : V k →ₛₗ[τ] V k' →ₗ[R] Z)
    (hB : ∀ g x y, B (ρ k g x) (ρ k' g y) = B x y)
    (x : HeightOneSpectrum (𝓞 E) × ℕ)
    (y : invariants ((ρ k).comp (residueLevel E (Fin n) w H).subtype))
    (z : invariants ((ρ k').comp (residueLevel E (Fin n) w H).subtype)) :
    B ((splitHeckeAwayFromLevel H ρ x).val k y) z =
      B y ((splitHeckeAwayFromLevel H ρ (x.1.conjPlace, x.2)).val k' z) := by
  by_cases hv : IsSplitOffLevel w x.1
  · simpa [coe_splitHeckeAwayFromLevel_apply hv,
      coe_splitHeckeAwayFromLevel_apply hv.conjPlace] using
      splitHeckeOperator_adjoint hv.conjPlace_ne B x.2
        (hv.mem_splitSphericalVectors y.property)
        (hv.mem_splitSphericalVectors z.property) fun g ↦ hB _
  · simp [splitHeckeAwayFromLevel_eq_zero_of_not_isSplitOffLevel hv,
      splitHeckeAwayFromLevel_eq_zero_of_not_isSplitOffLevel (v := x.1.conjPlace)
        (isSplitOffLevel_conjPlace_iff.not.mpr hv)]

/-- The **eigenpart** of an eigensystem `p` on the `k`-th level space: the vectors on which every
`T_x` acts by the scalar `p x`. -/
noncomputable def splitHeckeEigenPart (k : κ) (p : HeightOneSpectrum (𝓞 E) × ℕ → R) :
    Submodule R (invariants ((ρ k).comp (residueLevel E (Fin n) w H).subtype)) :=
  ⨅ x, ((splitHeckeAwayFromLevel H ρ x).val k).eigenspace (p x)

/-- The eigenpart of `p` is the joint eigenspace of the split Hecke operators away from the level
with eigenvalue function `p`. -/
theorem splitHeckeEigenPart_eq_iInf_eigenspace (k : κ) (p : HeightOneSpectrum (𝓞 E) × ℕ → R) :
    splitHeckeEigenPart H ρ k p = ⨅ x, ((splitHeckeAwayFromLevel H ρ x).val k).eigenspace (p x) :=
  (rfl)

variable {H ρ} in
/-- A vector lies in the eigenpart of `p` exactly when every `T_x` multiplies it by `p x`. -/
theorem mem_splitHeckeEigenPart_iff {k : κ} {p : HeightOneSpectrum (𝓞 E) × ℕ → R}
    {y : invariants ((ρ k).comp (residueLevel E (Fin n) w H).subtype)} :
    y ∈ splitHeckeEigenPart H ρ k p ↔ ∀ x, (splitHeckeAwayFromLevel H ρ x).val k y = p x • y := by
  simp only [splitHeckeEigenPart, Submodule.mem_iInf, End.mem_eigenspace_iff]

variable [IsDomain R]

/-- On a torsion-free level space the eigenparts are independent. -/
theorem iSupIndep_splitHeckeEigenPart (k : κ)
    [IsTorsionFree R (invariants ((ρ k).comp (residueLevel E (Fin n) w H).subtype))] :
    iSupIndep (splitHeckeEigenPart H ρ k) :=
  iSupIndep_iInf_eigenspace fun x ↦ (splitHeckeAwayFromLevel H ρ x).val k

/-- On a torsion-free noetherian level space only finitely many eigenparts are nonzero. -/
theorem finite_setOf_splitHeckeEigenPart_ne_bot (k : κ)
    [IsTorsionFree R (invariants ((ρ k).comp (residueLevel E (Fin n) w H).subtype))]
    [IsNoetherian R (invariants ((ρ k).comp (residueLevel E (Fin n) w H).subtype))] :
    {p | splitHeckeEigenPart H ρ k p ≠ ⊥}.Finite :=
  Submodule.finite_ne_bot_of_iSupIndep (iSupIndep_splitHeckeEigenPart H ρ k)

section Field

variable {𝕜 : Type*} [Field 𝕜] {V : κ → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module 𝕜 (V k)]
  (ρ : ∀ k, Representation 𝕜 (finiteAdelicUnitaryGroup E (Fin n)) (V k))

/-- **The eigenparts decompose** any finite-dimensional Hecke-stable subspace `p` of the level
space over an algebraically closed field if `ρ k` preserves a sesquilinear form `B` that is
anisotropic on `p`. -/
theorem iSup_inf_splitHeckeEigenPart_eq [StarRing 𝕜] [IsAlgClosed 𝕜] (k : κ)
    (p : Submodule 𝕜 (invariants ((ρ k).comp (residueLevel E (Fin n) w H).subtype)))
    [FiniteDimensional 𝕜 p]
    (hp : ∀ x, ∀ y ∈ p, (splitHeckeAwayFromLevel H ρ x).val k y ∈ p)
    (B : V k →ₗ⋆[𝕜] V k →ₗ[𝕜] 𝕜)
    (hB : ∀ y ∈ p, B y y = 0 → y = 0)
    (hρ : ∀ g x y, B (ρ k g x) (ρ k g y) = B x y) :
    ⨆ χ, p ⊓ splitHeckeEigenPart H ρ k χ = p := by
  let L := invariants ((ρ k).comp (residueLevel E (Fin n) w H).subtype)
  exact iSup_inf_iInf_eigenspace_of_adjoint_of_invariant
    (B := (B.comp L.subtype).compl₂ L.subtype)
    (fun x ↦ (splitHeckeAwayFromLevel H ρ x).val k)
    (fun x ↦ (splitHeckeAwayFromLevel H ρ (x.1.conjPlace, x.2)).val k) p
    hp (fun x ↦ hp (x.1.conjPlace, x.2)) hB
    (fun x y _ z _ ↦ splitHeckeAwayFromLevel_adjoint H ρ B hρ x y z)
    (fun x y z _ ↦ LinearMap.congr_fun (commute_splitHeckeAwayFromLevel_val H ρ x y k).eq z)
    (fun x z _ ↦ LinearMap.congr_fun (commute_splitHeckeAwayFromLevel_val H ρ x _ k).eq z)

/-- **The eigenparts span** a finite-dimensional level space over an algebraically closed field if
`ρ` preserves a sesquilinear form `B` that is anisotropic on it. -/
theorem iSup_splitHeckeEigenPart_eq_top [StarRing 𝕜] [IsAlgClosed 𝕜] (k : κ)
    [FiniteDimensional 𝕜 (invariants ((ρ k).comp (residueLevel E (Fin n) w H).subtype))]
    (B : V k →ₗ⋆[𝕜] V k →ₗ[𝕜] 𝕜)
    (hB : ∀ y ∈ invariants ((ρ k).comp (residueLevel E (Fin n) w H).subtype), B y y = 0 → y = 0)
    (hρ : ∀ g x y, B (ρ k g x) (ρ k g y) = B x y) :
    ⨆ p, splitHeckeEigenPart H ρ k p = ⊤ := by
  simpa using iSup_inf_splitHeckeEigenPart_eq H ρ k ⊤ (fun _ _ _ ↦ trivial) B
    (fun y _ hy ↦ Subtype.ext (hB y y.property hy)) hρ

open scoped Classical in
/-- **A Hecke element separating an eigenpart.** For an eigensystem `q` and a finite set `F` of
eigensystems, one element of the Hecke algebra away from the level is, on every level space of the
family, the identity on the eigenpart of `q` and zero on the eigenpart of every `d ∈ F`, `d ≠ q`. -/
theorem exists_heckeAlgebraAwayFromLevel_apply_splitHeckeEigenPart_eq_ite
    (q : HeightOneSpectrum (𝓞 E) × ℕ → 𝕜) (F : Finset (HeightOneSpectrum (𝓞 E) × ℕ → 𝕜)) :
    ∃ T : (residueLevel E (Fin n) w H).heckeAlgebraAwayFromLevel
      (supportedOn E (Fin n) (⋃ i, {w i, (w i).conjPlace})ᶜ) ρ,
      ∀ k, ∀ d ∈ insert q F, ∀ y ∈ splitHeckeEigenPart H ρ k d,
        T.val k y = if d = q then y else 0 := by
  obtain ⟨T, -, hT⟩ := exists_mem_adjoin_apply_eq_smul_of_mem_iInf_eigenspace
    (splitHeckeAwayFromLevel H ρ) (insert q F) fun d ↦ if d.val = q then 1 else 0
  refine ⟨T, fun k d hd y hy ↦ ?_⟩
  have h := hT ((Pi.evalAlgHom 𝕜 _ k).comp (Subalgebra.val _)) ⟨d, hd⟩ hy
  split_ifs at h ⊢ <;> simpa using h

end Field

end TauCeti
