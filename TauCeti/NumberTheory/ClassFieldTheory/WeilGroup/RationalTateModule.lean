/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
public import TauCeti.Analysis.Normed.Field.CompletedAlgClosure.CompletedIntegers
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.LubinTate
public import TauCeti.RingTheory.FormalGroup.LubinTate.RationalTateModule
public import TauCeti.RingTheory.FormalGroup.LubinTate.UniversalCover
public import TauCeti.LinearAlgebra.Dimension.FinrankOne

/-!
# The reciprocity map from the rational Tate module of a Lubin–Tate formal module

Let `K` be a nonarchimedean local field with uniformizer `π` and residue field of cardinality `q`,
let `C` be the completion of its algebraic closure, and let `f` be a Lubin–Tate polynomial for `π`.
Let `U` be the universal cover along `π` of the Lubin–Tate formal module of `f`. Its points `U(𝒪_C)`
over the integers of `C` form a `K`-vector space. When they are identified with the topologically
nilpotent elements of the tilt of `𝒪_C`, multiplication by `π` becomes the `q`-Frobenius.

The Weil group acts `K`-linearly on `U(𝒪_C)` by `w ⋆ x = π ^ (-deg w) • w(x)`, where `w(x)` is the
action through `𝒪_C` and `deg` is `1` on arithmetic Frobenius lifts. On the tilt this is the action
of `w` composed with the `-deg w`-th power of the `q`-Frobenius. The rational Tate module `V`, the
points whose zeroth coordinate is torsion, is a line in `U(𝒪_C)` stable under this action. Hence
`V ∖ {0}` is a torsor under `Kˣ`, and the Weil group acts on it through a homomorphism to `Kˣ`. This
file proves that this homomorphism is the Lubin–Tate reciprocity map
`w ↦ π ^ (-deg w) · χ_π(w)` (`TauCeti.ClassFieldTheory.lubinTateReciprocity`), so that the latter is
characterized by `w ⋆ s = rec(w) • s` for a single nonzero `s ∈ V`. Consequently the Weil group acts
transitively on `V ∖ {0}`, and it permutes the orbits of `𝒪[K]ˣ`, the components at level `𝒪[K]ˣ`,
simply transitively through its degree.

In the work of Fargues and Scholze, `U(𝒪_C)` is the space of sections of the line bundle `O(1)` on
the Fargues–Fontaine curve of the tilt of `C`, and `V ∖ {0}` consists of the nonzero sections that
vanish at the untilt `C`. The curve and the local Shimura tower whose components `V ∖ {0}`
parametrizes are not constructed here; the statements are about the universal cover.

## Main definitions

* `TauCeti.ClassFieldTheory.weilUniversalCover`: the action of the Weil group on `U(𝒪_C)`.
* `TauCeti.ClassFieldTheory.completedRationalTateModule`: the line `V`.

## Main results

* `TauCeti.ClassFieldTheory.coe_universalCoverHomeomorph_weilUniversalCover_pow`: the action on the
  tilt.
* `TauCeti.ClassFieldTheory.existsUnique_units_smul_eq`: `V ∖ {0}` is a torsor under `Kˣ`.
* `TauCeti.ClassFieldTheory.weilUniversalCover_eq_lubinTateReciprocity_smul` and
  `TauCeti.ClassFieldTheory.lubinTateReciprocity_eq_iff`: the Weil group acts on `V` through the
  reciprocity map, which is characterized by this.
* `TauCeti.ClassFieldTheory.existsUnique_exists_unit_smul_weilUniversalCover_eq_iff`: the action on
  components at level `𝒪[K]ˣ`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition II.2.2 and Corollary II.2.4.
* P. Scholze and J. Weinstein, *Moduli of p-divisible groups*, Camb. J. Math. 1 (2013),
  Proposition 3.1.3.
* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387.
-/

public section

noncomputable section

open Polynomial ValuativeRel
open scoped Topology

namespace TauCeti.ClassFieldTheory

open FormalGroup

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [ValuativeRel K] [IsNonarchimedeanLocalField K] {π : 𝒪[K]} (hπ : Irreducible π) {f : 𝒪[K][X]}
  (hf : IsLubinTatePolynomial π (Nat.card 𝓀[K]) f)

open CompletedIntegers

/-! ### The Lubin–Tate character on `𝒪_C` -/

/-- The embedding of the algebraic closure in `C`, over the valuation ring. -/
private def algebraicClosureEmbedding : AlgebraicClosure K →ₐ[𝒪[K]] CompletedAlgClosure K :=
  ((IsScalarTower.toAlgHom K (SpectralAlgClosure K) (CompletedAlgClosure K)).comp
    (SpectralAlgClosure.algEquiv K).toAlgHom).restrictScalars 𝒪[K]

omit [IsNonarchimedeanLocalField K] in
/-- The embedding is the canonical map to the completion. -/
private theorem algebraicClosureEmbedding_apply (x : AlgebraicClosure K) :
    algebraicClosureEmbedding x =
      ((SpectralAlgClosure.algEquiv K x : SpectralAlgClosure K) : CompletedAlgClosure K) := by
  simp [algebraicClosureEmbedding, UniformSpace.Completion.algebraMap_def]

/-- On `𝒪_C` the Lubin–Tate character of `σ` is its value on the class of `σ` in `G_K^ab`. -/
theorem character_galois (σ : Field.absoluteGaloisGroup K) :
    hf.character 𝒪[K] hπ (fun m ↦ splits_map_of_monic (hf.isMonicOfDegree_iterate m).monic)
      (galois σ : CompletedIntegers K ≃ₐ[𝒪[K]] CompletedIntegers K) =
        lubinTateCharacter hπ (σ : Field.absoluteGaloisGroupAbelianization K) := by
  have : FaithfulSMul 𝒪[K] (AlgebraicClosure K) := .trans 𝒪[K] K _
  have : FaithfulSMul 𝒪[K] (CompletedAlgClosure K) := .trans 𝒪[K] K _
  have hC (m : ℕ) : ((f.comp^[m] X).map (algebraMap 𝒪[K] (CompletedAlgClosure K))).Splits := by
    rw [← AlgHom.comp_algebraMap (val K), ← Polynomial.map_map]
    exact (splits_map_of_monic (hf.isMonicOfDegree_iterate m).monic).map _
  rw [lubinTateCharacter_mk hπ hf]
  -- Compare both sides with the character of `σ` on `C`.
  refine (IsLubinTatePolynomial.character_eq_of_commutes (K' := K)
    (σ' := (σ.toContinuousAlgEquiv : CompletedAlgClosure K ≃ₐ[K] CompletedAlgClosure K)) hπ hf _ hC
    (val K) fun x ↦ ?_).symm.trans
    (IsLubinTatePolynomial.character_eq_of_commutes hπ hf _ hC
      (algebraicClosureEmbedding (K := K)) fun x ↦ ?_)
  · exact (val_galois σ x).symm
  · rw [ContinuousAlgEquiv.coe_toAlgEquiv, algebraicClosureEmbedding_apply,
      Field.absoluteGaloisGroup.toContinuousAlgEquiv_coe, algebraicClosureEmbedding_apply,
      SpectralAlgClosure.absoluteGaloisGroupEquiv_apply, AlgEquiv.symm_apply_apply]
    -- `Field.absoluteGaloisGroup K` is by definition the group of these automorphisms.
    rfl

/-! ### The Weil action on the universal cover -/

/-- The points over `𝒪_C` of the universal cover of the Lubin–Tate formal module of `f`. -/
abbrev CompletedUniversalCover : Type :=
  (hf.isLubinTateSeries.formalModule hπ).universalCover π (CompletedIntegers K)

/-- The universal cover of a Lubin–Tate formal module is a vector space over `K = 𝒪[K][1/π]`. -/
@[expose, instance_reducible]
def completedUniversalCoverModule {g : PowerSeries 𝒪[K]}
    (hg : IsLubinTateSeries π (Nat.card 𝓀[K]) g) :
    Module K ((hg.formalModule hπ).universalCover π (CompletedIntegers K)) :=
  have := hπ.isLocalizationAway_fractionRing (K := K)
  (hg.formalModule hπ).universalCoverModule π (CompletedIntegers K) K

attribute [local instance] completedUniversalCoverModule

/-- The action of the absolute Galois group on the points over `𝒪_C` of the universal cover, through
its action on `𝒪_C`. It is `K`-linear, since the formal module is defined over `𝒪[K]`. -/
def galoisUniversalCover : Representation K (Field.absoluteGaloisGroup K)
    (CompletedUniversalCover hπ hf) where
  toFun σ :=
    have := hπ.isLocalizationAway_fractionRing (K := K)
    { toFun := (hf.isLubinTateSeries.formalModule hπ).mapUniversalCover π
        (galois σ : CompletedIntegers K →A[𝒪[K]] CompletedIntegers K)
      map_add' := map_add _
      map_smul' := FormalModule.mapUniversalCover_smul K _ }
  map_one' := LinearMap.ext fun x ↦ FormalModule.universalCover_ext 0 fun n _ ↦ by simp
  map_mul' σ τ := LinearMap.ext fun x ↦ FormalModule.universalCover_ext 0 fun n _ ↦ by
    simp

/-- The Galois group acts on the coordinates. -/
@[simp]
theorem galoisUniversalCover_apply (σ : Field.absoluteGaloisGroup K)
    (x : CompletedUniversalCover hπ hf) :
    galoisUniversalCover hπ hf σ x = (hf.isLubinTateSeries.formalModule hπ).mapUniversalCover π
      (galois σ : CompletedIntegers K →A[𝒪[K]] CompletedIntegers K) x :=
  (rfl)

/-- **The action of the Weil group on the universal cover**: `w ⋆ x = π ^ (-deg w) • w(x)`, where
`w(x)` is the Galois action through `𝒪_C` and `deg` is `1` on arithmetic Frobenius lifts. On the
tilt this composes `w` with a power of Frobenius; see
`TauCeti.ClassFieldTheory.coe_universalCoverHomeomorph_weilUniversalCover_pow`. -/
def weilUniversalCover : Representation K (WeilGroup K) (CompletedUniversalCover hπ hf) where
  toFun w := ((Units.mk0 (π : K) fun h ↦ hπ.ne_zero (Subtype.ext h)) ^
      (-(weilDegree K w).toAdd) : Kˣ).val • galoisUniversalCover hπ hf (weilToAbsolute K w)
  map_one' := by simp
  map_mul' w w' := by
    rw [map_mul (weilDegree K), map_mul (weilToAbsolute K), map_mul (galoisUniversalCover hπ hf),
      toAdd_mul, neg_add, zpow_add, Units.val_mul, smul_mul_smul_comm]

/-- The defining formula of the Weil action. -/
theorem weilUniversalCover_apply {ϖ : Kˣ} (hϖ : (ϖ : K) = π) (w : WeilGroup K)
    (x : CompletedUniversalCover hπ hf) :
    weilUniversalCover hπ hf w x = ((ϖ ^ (-(weilDegree K w).toAdd) : Kˣ) : K) •
      galoisUniversalCover hπ hf (weilToAbsolute K w) x := by
  obtain rfl : ϖ = Units.mk0 (π : K) fun h ↦ hπ.ne_zero (Subtype.ext h) := Units.ext hϖ
  -- This is the definition of the action.
  rfl

/-! ### The torsor of nonzero elements of the rational Tate module -/

/-- The rational Tate module over `𝒪_C` of the Lubin–Tate formal module of `f`: the points of the
universal cover whose zeroth coordinate is killed by a power of `π`. -/
abbrev completedRationalTateModule : Submodule K (CompletedUniversalCover hπ hf) :=
  have := hπ.isLocalizationAway_fractionRing (K := K)
  (hf.isLubinTateSeries.formalModule hπ).rationalTateModule π (CompletedIntegers K) K

/-- The rational Tate module is one-dimensional. -/
theorem finrank_completedRationalTateModule :
    Module.finrank K (completedRationalTateModule hπ hf) = 1 :=
  have := hπ.isLocalizationAway_fractionRing (K := K)
  hf.finrank_rationalTateModule hπ K
    (CompletedIntegers.isTopologicallyNilpotent_algebraMap hπ.not_isUnit)
    (fun m ↦ splits_map_of_monic (hf.isMonicOfDegree_iterate m).monic)

variable {hπ hf}

/-- **The nonzero elements of the rational Tate module form a torsor under `Kˣ`.** -/
theorem existsUnique_units_smul_eq {s t : CompletedUniversalCover hπ hf}
    (hs : s ∈ completedRationalTateModule hπ hf) (hs₀ : s ≠ 0)
    (ht : t ∈ completedRationalTateModule hπ hf) (ht₀ : t ≠ 0) :
    ∃! c : Kˣ, (c : K) • s = t := by
  obtain ⟨c, hc⟩ := exists_units_smul_eq_of_finrank_eq_one
    (finrank_completedRationalTateModule hπ hf) (x := ⟨t, ht⟩) (y := ⟨s, hs⟩)
    (fun h ↦ ht₀ (congrArg Subtype.val h)) fun h ↦ hs₀ (congrArg Subtype.val h)
  refine ⟨c, congrArg Subtype.val hc, fun d hd ↦ Units.ext <| smul_left_injective K hs₀ ?_⟩
  exact hd.trans (congrArg Subtype.val hc).symm

/-- **The Weil group acts on the rational Tate module through the reciprocity map**:
`w ⋆ s = rec(w) • s`. -/
theorem weilUniversalCover_eq_lubinTateReciprocity_smul (w : WeilGroup K)
    {s : CompletedUniversalCover hπ hf} (hs : s ∈ completedRationalTateModule hπ hf) :
    weilUniversalCover hπ hf w s =
      (lubinTateReciprocity hπ (w : TopologicalAbelianization (WeilGroup K)) : K) • s := by
  have := hπ.isLocalizationAway_fractionRing (K := K)
  let _ := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule (CompletedIntegers K)
  have := (hf.isLubinTateSeries.formalModule hπ).isScalarTower_universalCoverModule π
    (CompletedIntegers K) K
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : Kˣ, (ϖ : K) = π :=
    ⟨Units.mk0 (π : K) fun h ↦ hπ.ne_zero (Subtype.ext h), rfl⟩
  rw [weilUniversalCover_apply hπ hf hϖ, lubinTateReciprocity_apply hπ _ hϖ,
    weilDegreeAbelianization_mk, weilToAbsoluteAbelianization_mk, galoisUniversalCover_apply,
    hf.mapUniversalCover_eq_character_smul hπ
      (fun m ↦ splits_map_of_monic (hf.isMonicOfDegree_iterate m).monic) K _ hs,
    character_galois, Units.val_mul, mul_smul]
  congr 1
  exact (algebraMap_smul K _ s).symm

/-- The Weil group preserves the rational Tate module. -/
theorem weilUniversalCover_mem (w : WeilGroup K) {s : CompletedUniversalCover hπ hf}
    (hs : s ∈ completedRationalTateModule hπ hf) :
    weilUniversalCover hπ hf w s ∈ completedRationalTateModule hπ hf := by
  rw [weilUniversalCover_eq_lubinTateReciprocity_smul w hs]
  exact Submodule.smul_mem _ _ hs

/-- **The reciprocity map is characterized by the torsor**: for one nonzero element `s` of the
rational Tate module, `rec(w)` is the unique `c ∈ Kˣ` with `w ⋆ s = c • s`. -/
theorem lubinTateReciprocity_eq_iff (w : WeilGroup K) {s : CompletedUniversalCover hπ hf}
    (hs : s ∈ completedRationalTateModule hπ hf) (hs₀ : s ≠ 0) {c : Kˣ} :
    lubinTateReciprocity hπ (w : TopologicalAbelianization (WeilGroup K)) = c ↔
      weilUniversalCover hπ hf w s = (c : K) • s := by
  rw [weilUniversalCover_eq_lubinTateReciprocity_smul w hs, smul_left_inj hs₀,
    Units.val_inj]

/-- **The Weil group acts transitively** on the nonzero elements of the rational Tate module. -/
theorem exists_weilUniversalCover_eq {s t : CompletedUniversalCover hπ hf}
    (hs : s ∈ completedRationalTateModule hπ hf) (hs₀ : s ≠ 0)
    (ht : t ∈ completedRationalTateModule hπ hf) (ht₀ : t ≠ 0) :
    ∃ w : WeilGroup K, weilUniversalCover hπ hf w s = t := by
  obtain ⟨c, hc, -⟩ := existsUnique_units_smul_eq hs hs₀ ht ht₀
  obtain ⟨w, hw⟩ := (bijective_lubinTateReciprocity hπ).surjective c
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective w
  exact ⟨w, ((lubinTateReciprocity_eq_iff w hs hs₀).1 hw).trans hc⟩

/-! ### Components at level `𝒪[K]ˣ` -/

/-- Two multiples `c • s` and `c' • s` of a nonzero element differ by a unit of `𝒪[K]` exactly when
`c` and `c'` have the same normalized valuation. -/
theorem exists_unit_smul_smul_eq_iff {s : CompletedUniversalCover hπ hf} (hs₀ : s ≠ 0)
    (c c' : Kˣ) :
    (∃ u : 𝒪[K]ˣ, ((u : 𝒪[K]) : K) • (c : K) • s = (c' : K) • s) ↔
      normalizedValuation K c = normalizedValuation K c' := by
  simp only [smul_smul, smul_left_inj hs₀]
  have hunits (u : 𝒪[K]ˣ) : ((u : 𝒪[K]) : K) * c = c' ↔
      Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u = c' * c⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, Units.ext_iff, Units.val_mul, Units.coe_map]
    -- `Subring.subtype` is the coercion.
    rfl
  simp only [hunits]
  rw [eq_comm, ← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker,
    ker_normalizedValuation, mem_unitFiltration_iff_exists]
  simp [Units.ext_iff]

/-- `w • s` and `w' • s` lie in the same component at level `𝒪[K]ˣ` exactly when `w` and `w'` have
the same degree. -/
theorem exists_unit_smul_weilUniversalCover_eq_iff (w w' : WeilGroup K)
    {s : CompletedUniversalCover hπ hf}
    (hs : s ∈ completedRationalTateModule hπ hf) (hs₀ : s ≠ 0) :
    (∃ u : 𝒪[K]ˣ, ((u : 𝒪[K]) : K) • weilUniversalCover hπ hf w s =
      weilUniversalCover hπ hf w' s) ↔ weilDegree K w = weilDegree K w' := by
  simp only [weilUniversalCover_eq_lubinTateReciprocity_smul _ hs,
    exists_unit_smul_smul_eq_iff hs₀, normalizedValuation_lubinTateReciprocity,
    weilDegreeAbelianization_mk, inv_inj]

/-- **The Weil group acts on the components at level `𝒪[K]ˣ` simply transitively through its
degree.** For nonzero elements `s` and `t` of the rational Tate module there is a unique integer `n`
such that the elements of the Weil group carrying `s` into the component of `t` are those of
degree `n`. -/
theorem existsUnique_exists_unit_smul_weilUniversalCover_eq_iff
    {s t : CompletedUniversalCover hπ hf}
    (hs : s ∈ completedRationalTateModule hπ hf) (hs₀ : s ≠ 0)
    (ht : t ∈ completedRationalTateModule hπ hf) (ht₀ : t ≠ 0) :
    ∃! n : Multiplicative ℤ, ∀ w : WeilGroup K,
      (∃ u : 𝒪[K]ˣ, ((u : 𝒪[K]) : K) • weilUniversalCover hπ hf w s = t) ↔
        weilDegree K w = n := by
  obtain ⟨w₀, rfl⟩ := exists_weilUniversalCover_eq hs hs₀ ht ht₀
  refine ⟨weilDegree K w₀, fun w ↦ exists_unit_smul_weilUniversalCover_eq_iff w w₀ hs hs₀,
    fun n hn ↦ ?_⟩
  exact ((hn w₀).1 ⟨1, by simp⟩).symm

/-! ### The action on the tilt -/

section Tilt

variable {T : Type*} [CommRing T] [Algebra 𝒪[K] T] [UniformSpace T] [IsUniformAddGroup T]
  [CompleteSpace T] [T2Space T] [IsTopologicalRing T] [IsLinearTopology T T]
  {p r : ℕ} [Fact p.Prime] [CharP T p] (hq : Nat.card 𝓀[K] = p ^ r)
  (φ : CompletedIntegers K →A[𝒪[K]] T) (hT : algebraMap 𝒪[K] T π = 0)
  (hker : ∀ U ∈ 𝓝 (0 : CompletedIntegers K), ∃ n : ℕ,
    ((RingHom.ker (φ : CompletedIntegers K →+* T) ^ n : Ideal (CompletedIntegers K)) :
      Set (CompletedIntegers K)) ⊆ U)
  (hφ : IsOpenMap φ) (hφs : Function.Surjective φ)

/-- **The Weil action on the tilt.** Let `φ : 𝒪_C → T` be a quotient as in
`TauCeti.IsLubinTateSeries.universalCoverHomeomorphTopNilpotentPerfection`, which identifies the
universal cover with the topologically nilpotent elements of the perfection of `T`, and let `β` be
the action of `w` on `T`. Then `w` acts on these elements as `β` composed with the `-deg w`-th power
of the `q`-Frobenius. The statement avoids negative powers by writing `deg w = b - a`. -/
theorem coe_universalCoverHomeomorph_weilUniversalCover_pow (w : WeilGroup K) {a b : ℕ}
    (hw : (weilDegree K w).toAdd = (b : ℤ) - a) (β : T →A[𝒪[K]] T)
    (hβ : φ.comp (galois (weilToAbsolute K w) :
      CompletedIntegers K →A[𝒪[K]] CompletedIntegers K) = β.comp φ)
    (x : CompletedUniversalCover hπ hf) :
    (hf.isLubinTateSeries.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs
        (weilUniversalCover hπ hf w x) : Perfection T p) ^ (p ^ r) ^ b =
      Perfection.map p (β : T →+* T)
        (hf.isLubinTateSeries.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs
          x) ^ (p ^ r) ^ a := by
  have := hπ.isLocalizationAway_fractionRing (K := K)
  let _ := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule (CompletedIntegers K)
  have := (hf.isLubinTateSeries.formalModule hπ).isScalarTower_universalCoverModule π
    (CompletedIntegers K) K
  have hpow (n : ℕ) (y : CompletedUniversalCover hπ hf) :
      (hf.isLubinTateSeries.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs
        (π ^ n • y) : Perfection T p) =
      (hf.isLubinTateSeries.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs
        y : Perfection T p) ^ (p ^ r) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul,
        hf.isLubinTateSeries.coe_universalCoverHomeomorphTopNilpotentPerfection_smul, ih,
        ← pow_mul, ← pow_succ]
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : Kˣ, (ϖ : K) = π :=
    ⟨Units.mk0 (π : K) fun h ↦ hπ.ne_zero (Subtype.ext h), rfl⟩
  have h : π ^ b • weilUniversalCover hπ hf w x =
      π ^ a • galoisUniversalCover hπ hf (weilToAbsolute K w) x := by
    rw [weilUniversalCover_apply hπ hf hϖ, hw, ← algebraMap_smul K (π ^ b),
      ← algebraMap_smul K (π ^ a), smul_smul]
    congr 1
    -- Both scalars are `ϖ ^ a`, as `b + -(b - a) = a`.
    rw [map_pow, map_pow, show algebraMap 𝒪[K] K π = ϖ from hϖ.symm, ← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add,
      neg_sub, add_sub_cancel]
  rw [← hpow, h, hpow, galoisUniversalCover_apply,
    hf.isLubinTateSeries.coe_universalCoverHomeomorphTopNilpotentPerfection_mapUniversalCover hπ hq
      φ hT hker hφ hφs φ hT hker hφ hφs _ β hβ]

end Tilt

end TauCeti.ClassFieldTheory
