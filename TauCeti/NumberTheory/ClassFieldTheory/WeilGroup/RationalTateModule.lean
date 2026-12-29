/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.RationalTateModule
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.LubinTate
public import TauCeti.RingTheory.FormalGroup.LubinTate.UniversalCover
import TauCeti.NumberTheory.GaloisRepresentation.Unramified.WeilCharacter
import TauCeti.RepresentationTheory.Character.Twist

/-!
# The reciprocity map from the rational Tate module of a Lubin–Tate formal module

Let `K` be a nonarchimedean local field with uniformizer `π` and residue field of cardinality `q`,
let `C` be the completion of its algebraic closure, and let `g` be a Lubin–Tate series for `π`.
Let `U` be the universal cover along `π` of the Lubin–Tate formal module of `g`. Its points `U(𝒪_C)`
over the integers of `C` form a `K`-vector space. When they are identified with the topologically
nilpotent elements of the tilt of `𝒪_C`, multiplication by `π` becomes the `q`-Frobenius.

The Weil group acts `K`-linearly on `U(𝒪_C)` by `w ⋆ x = π ^ (-deg w) • w(x)`, where `w(x)` is the
action through `𝒪_C` and `deg` is `1` on arithmetic Frobenius lifts. On the tilt this is the action
of `w` composed with the `-deg w`-th power of the `q`-Frobenius. It preserves the rational Tate
module `V`, the points whose zeroth coordinate is torsion. If `g` is a Lubin–Tate polynomial, then
`V` is a line in `U(𝒪_C)`. Hence `V ∖ {0}` is a torsor under `Kˣ`
(`TauCeti.ClassFieldTheory.existsUnique_units_smul_eq`), and the Weil group acts on it through a
homomorphism to `Kˣ`. This file proves that this homomorphism is the Lubin–Tate reciprocity map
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

## Main results

* `TauCeti.ClassFieldTheory.coe_universalCoverHomeomorph_weilUniversalCover_pow`: the action on the
  tilt.
* `TauCeti.ClassFieldTheory.weilUniversalCover_mem`: the Weil group preserves `V`.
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

variable {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [ValuativeRel K] [IsNonarchimedeanLocalField K] {π : 𝒪[K]} (hπ : Irreducible π)
  {g : PowerSeries 𝒪[K]} (hg : IsLubinTateSeries π (Nat.card 𝓀[K]) g)

/-! ### The Weil action on the universal cover -/

attribute [local instance] completedUniversalCoverModule

/-- **The action of the Weil group on the universal cover**: `w ⋆ x = π ^ (-deg w) • w(x)`, where
`w(x)` is the Galois action through `𝒪_C` and `deg` is `1` on arithmetic Frobenius lifts. On the
tilt this composes `w` with a power of Frobenius; see
`TauCeti.ClassFieldTheory.coe_universalCoverHomeomorph_weilUniversalCover_pow`. -/
def weilUniversalCover : Representation K (WeilGroup K) (CompletedUniversalCover hπ hg) :=
  Representation.charTwist
    (GaloisRep.weilUnramifiedHom K (Units.mk0 (π : K) fun h ↦ hπ.ne_zero (Subtype.ext h))⁻¹)
    ((galoisUniversalCover hπ hg).comp (weilToAbsolute K))

/-- The defining formula of the Weil action. -/
theorem weilUniversalCover_apply {ϖ : Kˣ} (hϖ : (ϖ : K) = π) (w : WeilGroup K)
    (x : CompletedUniversalCover hπ hg) :
    weilUniversalCover hπ hg w x = ((ϖ ^ (-(weilDegree K w).toAdd) : Kˣ) : K) •
      galoisUniversalCover hπ hg (weilToAbsolute K w) x := by
  obtain rfl : ϖ = Units.mk0 (π : K) fun h ↦ hπ.ne_zero (Subtype.ext h) := Units.ext hϖ
  rw [weilUniversalCover, Representation.charTwist_apply_apply, GaloisRep.weilUnramifiedHom_apply,
    inv_zpow', MonoidHom.comp_apply]

variable {hπ hg} in
/-- The Weil group preserves the rational Tate module. -/
theorem weilUniversalCover_mem (w : WeilGroup K) {s : CompletedUniversalCover hπ hg}
    (hs : s ∈ completedRationalTateModule hπ hg) :
    weilUniversalCover hπ hg w s ∈ completedRationalTateModule hπ hg := by
  rw [weilUniversalCover_apply hπ hg (Units.val_mk0 fun h ↦ hπ.ne_zero (Subtype.ext h))]
  exact Submodule.smul_mem _ _ (galoisUniversalCover_mem _ hs)

/-! ### The action on the tilt -/

section Tilt

variable {hπ hg}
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
    (hβ : φ.comp ((weilToAbsolute K w).toCompletedIntegersEquiv :
      CompletedIntegers K →A[𝒪[K]] CompletedIntegers K) = β.comp φ)
    (x : CompletedUniversalCover hπ hg) :
    (hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs
        (weilUniversalCover hπ hg w x) : Perfection T p) ^ (p ^ r) ^ b =
      Perfection.map p (β : T →+* T)
        (hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs x) ^
          (p ^ r) ^ a := by
  have := hπ.isLocalizationAway_fractionRing (K := K)
  let _ := (hg.formalModule hπ).topNilpotentPointModule (CompletedIntegers K)
  have := (hg.formalModule hπ).isScalarTower_universalCoverModule π (CompletedIntegers K) K
  have hpow (n : ℕ) (y : CompletedUniversalCover hπ hg) :
      (hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs
        (π ^ n • y) : Perfection T p) =
      (hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs
        y : Perfection T p) ^ (p ^ r) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul,
        hg.coe_universalCoverHomeomorphTopNilpotentPerfection_smul, ih,
        ← pow_mul, ← pow_succ]
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : Kˣ, (ϖ : K) = π :=
    ⟨Units.mk0 (π : K) fun h ↦ hπ.ne_zero (Subtype.ext h), rfl⟩
  have hunits : ϖ ^ b * ϖ ^ (-((b : ℤ) - a)) = ϖ ^ a := by
    rw [← zpow_natCast, ← zpow_add, neg_sub, add_sub_cancel, zpow_natCast]
  have hscalar : (π : K) ^ b * ((ϖ ^ (-((b : ℤ) - a)) : Kˣ) : K) = (π : K) ^ a := by
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, hϖ] using congrArg Units.val hunits
  have h : π ^ b • weilUniversalCover hπ hg w x =
      π ^ a • galoisUniversalCover hπ hg (weilToAbsolute K w) x := by
    rw [weilUniversalCover_apply hπ hg hϖ, hw, ← algebraMap_smul K (π ^ b),
      ← algebraMap_smul K (π ^ a), smul_smul, map_pow, map_pow,
      Algebra.algebraMap_ofSubsemiring_apply, hscalar]
  rw [← hpow, h, hpow, galoisUniversalCover_apply,
    hg.coe_universalCoverHomeomorphTopNilpotentPerfection_mapUniversalCover hπ hq
      φ hT hker hφ hφs φ hT hker hφ hφs _ β hβ]

end Tilt

/-! ### The action on the nonzero elements of the rational Tate module -/

section Reciprocity

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [ValuativeRel K] [IsNonarchimedeanLocalField K] {π : 𝒪[K]} {hπ : Irreducible π} {f : 𝒪[K][X]}
  (hf : IsLubinTatePolynomial π (Nat.card 𝓀[K]) f)

/-- **The Weil group acts on the rational Tate module through the reciprocity map**:
`w ⋆ s = rec(w) • s`. -/
theorem weilUniversalCover_eq_lubinTateReciprocity_smul (w : WeilGroup K)
    {s : CompletedUniversalCover hπ hf.isLubinTateSeries}
    (hs : s ∈ completedRationalTateModule hπ hf.isLubinTateSeries) :
    weilUniversalCover hπ hf.isLubinTateSeries w s =
      (lubinTateReciprocity hπ (w : TopologicalAbelianization (WeilGroup K)) : K) • s := by
  have := hπ.isLocalizationAway_fractionRing (K := K)
  let _ := (hf.isLubinTateSeries.formalModule hπ).topNilpotentPointModule (CompletedIntegers K)
  have := (hf.isLubinTateSeries.formalModule hπ).isScalarTower_universalCoverModule π
    (CompletedIntegers K) K
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : Kˣ, (ϖ : K) = π :=
    ⟨Units.mk0 (π : K) fun h ↦ hπ.ne_zero (Subtype.ext h), rfl⟩
  rw [weilUniversalCover_apply hπ hf.isLubinTateSeries hϖ, lubinTateReciprocity_apply hπ _ hϖ,
    weilDegreeAbelianization_mk, weilToAbsoluteAbelianization_mk, galoisUniversalCover_apply,
    hf.mapUniversalCover_eq_character_smul hπ
      (fun m ↦ (hf.isMonicOfDegree_iterate m).monic.splits_map_completedIntegers) K _ hs,
    character_toCompletedIntegersEquiv, Units.val_mul, mul_smul]
  rw [← algebraMap_smul K (_ : 𝒪[K]) s, Algebra.algebraMap_ofSubsemiring_apply]
  simp

/-- **The reciprocity map is characterized by the torsor**: for one nonzero element `s` of the
rational Tate module, `rec(w)` is the unique `c ∈ Kˣ` with `w ⋆ s = c • s`. -/
theorem lubinTateReciprocity_eq_iff (w : WeilGroup K)
    {s : CompletedUniversalCover hπ hf.isLubinTateSeries}
    (hs : s ∈ completedRationalTateModule hπ hf.isLubinTateSeries) (hs₀ : s ≠ 0) {c : Kˣ} :
    lubinTateReciprocity hπ (w : TopologicalAbelianization (WeilGroup K)) = c ↔
      weilUniversalCover hπ hf.isLubinTateSeries w s = (c : K) • s := by
  rw [weilUniversalCover_eq_lubinTateReciprocity_smul hf w hs, smul_left_inj hs₀,
    Units.val_inj]

/-- **The Weil group acts transitively** on the nonzero elements of the rational Tate module. -/
theorem exists_weilUniversalCover_eq {s t : CompletedUniversalCover hπ hf.isLubinTateSeries}
    (hs : s ∈ completedRationalTateModule hπ hf.isLubinTateSeries) (hs₀ : s ≠ 0)
    (ht : t ∈ completedRationalTateModule hπ hf.isLubinTateSeries) (ht₀ : t ≠ 0) :
    ∃ w : WeilGroup K, weilUniversalCover hπ hf.isLubinTateSeries w s = t := by
  obtain ⟨c, hc, -⟩ := existsUnique_units_smul_eq hf hs hs₀ ht ht₀
  obtain ⟨w, hw⟩ := (bijective_lubinTateReciprocity hπ).surjective c
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective w
  exact ⟨w, ((lubinTateReciprocity_eq_iff hf w hs hs₀).1 hw).trans hc⟩

/-! ### Components at level `𝒪[K]ˣ` -/

/-- `w • s` and `w' • s` lie in the same component at level `𝒪[K]ˣ` exactly when `w` and `w'` have
the same degree. -/
theorem exists_unit_smul_weilUniversalCover_eq_iff (w w' : WeilGroup K)
    {s : CompletedUniversalCover hπ hf.isLubinTateSeries}
    (hs : s ∈ completedRationalTateModule hπ hf.isLubinTateSeries) (hs₀ : s ≠ 0) :
    (∃ u : 𝒪[K]ˣ, ((u : 𝒪[K]) : K) • weilUniversalCover hπ hf.isLubinTateSeries w s =
      weilUniversalCover hπ hf.isLubinTateSeries w' s) ↔ weilDegree K w = weilDegree K w' := by
  simp only [weilUniversalCover_eq_lubinTateReciprocity_smul hf _ hs,
    exists_unit_smul_smul_eq_iff hs₀, normalizedValuation_lubinTateReciprocity,
    weilDegreeAbelianization_mk, inv_inj]

/-- **The Weil group acts on the components at level `𝒪[K]ˣ` simply transitively through its
degree.** For nonzero elements `s` and `t` of the rational Tate module there is a unique integer `n`
such that the elements of the Weil group carrying `s` into the component of `t` are those of
degree `n`. -/
theorem existsUnique_exists_unit_smul_weilUniversalCover_eq_iff
    {s t : CompletedUniversalCover hπ hf.isLubinTateSeries}
    (hs : s ∈ completedRationalTateModule hπ hf.isLubinTateSeries) (hs₀ : s ≠ 0)
    (ht : t ∈ completedRationalTateModule hπ hf.isLubinTateSeries) (ht₀ : t ≠ 0) :
    ∃! n : Multiplicative ℤ, ∀ w : WeilGroup K,
      (∃ u : 𝒪[K]ˣ, ((u : 𝒪[K]) : K) • weilUniversalCover hπ hf.isLubinTateSeries w s = t) ↔
        weilDegree K w = n := by
  obtain ⟨w₀, rfl⟩ := exists_weilUniversalCover_eq hf hs hs₀ ht ht₀
  refine ⟨weilDegree K w₀, fun w ↦ exists_unit_smul_weilUniversalCover_eq_iff hf w w₀ hs hs₀,
    fun n hn ↦ ?_⟩
  exact ((hn w₀).1 ⟨1, by simp⟩).symm

end Reciprocity

end TauCeti.ClassFieldTheory
