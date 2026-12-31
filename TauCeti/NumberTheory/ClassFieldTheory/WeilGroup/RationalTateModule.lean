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
module `V`, the points whose zeroth coordinate is torsion, which is a line in `U(𝒪_C)`. Hence
`V ∖ {0}` is a torsor under `Kˣ`
(`TauCeti.ClassFieldTheory.existsUnique_units_smul_eq_of_mem_completedIntegersRationalTateModule`),
and the Weil group acts on it through a homomorphism to `Kˣ`. This file proves that this
homomorphism is the Lubin–Tate reciprocity map `w ↦ π ^ (-deg w) · χ_π(w)`
(`TauCeti.ClassFieldTheory.lubinTateReciprocity`), so that the latter is characterized by
`w ⋆ s = rec(w) • s` for a single nonzero `s ∈ V`. Consequently the Weil group acts transitively on
`V ∖ {0}`, and it permutes the orbits of `𝒪[K]ˣ`, the components at level `𝒪[K]ˣ`, simply
transitively through its degree.

In the work of Fargues and Scholze, `U(𝒪_C)` is the space of sections of the line bundle `O(1)` on
the Fargues–Fontaine curve of the tilt of `C`, and `V ∖ {0}` consists of the nonzero sections that
vanish at the untilt `C`. The curve and the local Shimura tower whose components `V ∖ {0}`
parametrizes are not constructed here; the statements are about the universal cover.

## Main definitions

* `TauCeti.ClassFieldTheory.universalCoverWeilRepresentation`: the action of the Weil group on
  `U(𝒪_C)`.

## Main results

All names are in the namespace `TauCeti.ClassFieldTheory`.

* `coe_universalCoverHomeomorphTopNilpotentPerfection_universalCoverWeilRepresentation_pow`:
  the action on the tilt.
* `universalCoverWeilRepresentation_mem_completedIntegersRationalTateModule`: the Weil group
  preserves `V`.
* `universalCoverWeilRepresentation_eq_lubinTateReciprocity_smul` and `lubinTateReciprocity_eq_iff`:
  the Weil group acts on `V` through the reciprocity map, which is characterized by this.
* `existsUnique_exists_unit_smul_universalCoverWeilRepresentation_eq_iff`: the action on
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

attribute [local instance] completedIntegersUniversalCoverModule

/-- **The action of the Weil group on the universal cover**: `w ⋆ x = π ^ (-deg w) • w(x)`, where
`w(x)` is the Galois action through `𝒪_C` and `deg` is `1` on arithmetic Frobenius lifts. On the
tilt this composes `w` with a power of Frobenius; see
`coe_universalCoverHomeomorphTopNilpotentPerfection_universalCoverWeilRepresentation_pow`. -/
def universalCoverWeilRepresentation :
    Representation K (WeilGroup K) (CompletedIntegersUniversalCover hπ hg) :=
  Representation.charTwist
    (GaloisRep.weilUnramifiedHom K (Units.mk0 (π : K) hπ.coe_ne_zero)⁻¹)
    ((universalCoverGaloisRepresentation hπ hg).comp (weilToAbsolute K))

/-- The defining formula of the Weil action. -/
theorem universalCoverWeilRepresentation_apply {ϖ : Kˣ} (hϖ : (ϖ : K) = π) (w : WeilGroup K)
    (x : CompletedIntegersUniversalCover hπ hg) :
    universalCoverWeilRepresentation hπ hg w x = ((ϖ ^ (-(weilDegree K w).toAdd) : Kˣ) : K) •
      universalCoverGaloisRepresentation hπ hg (weilToAbsolute K w) x := by
  obtain rfl : ϖ = Units.mk0 (π : K) hπ.coe_ne_zero := Units.ext hϖ
  rw [universalCoverWeilRepresentation, Representation.charTwist_apply_apply,
    GaloisRep.weilUnramifiedHom_apply, inv_zpow', MonoidHom.comp_apply]

variable {hπ hg} in
/-- The Weil group preserves the rational Tate module. -/
theorem universalCoverWeilRepresentation_mem_completedIntegersRationalTateModule (w : WeilGroup K)
    {s : CompletedIntegersUniversalCover hπ hg}
    (hs : s ∈ completedIntegersRationalTateModule hπ hg) :
    universalCoverWeilRepresentation hπ hg w s ∈ completedIntegersRationalTateModule hπ hg := by
  rw [universalCoverWeilRepresentation_apply hπ hg (Units.val_mk0 hπ.coe_ne_zero)]
  exact Submodule.smul_mem _ _
    ((weilToAbsolute K w).universalCoverGaloisRepresentation_mem_completedIntegersRationalTateModule
      hs)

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
theorem coe_universalCoverHomeomorphTopNilpotentPerfection_universalCoverWeilRepresentation_pow
    (w : WeilGroup K) {a b : ℕ}
    (hw : (weilDegree K w).toAdd = (b : ℤ) - a) (β : T →A[𝒪[K]] T)
    (hβ : φ.comp ((weilToAbsolute K w).toCompletedIntegersEquiv :
      CompletedIntegers K →A[𝒪[K]] CompletedIntegers K) = β.comp φ)
    (x : CompletedIntegersUniversalCover hπ hg) :
    (hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs
        (universalCoverWeilRepresentation hπ hg w x) : Perfection T p) ^ (p ^ r) ^ b =
      Perfection.map p (β : T →+* T)
        (hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs x) ^
          (p ^ r) ^ a := by
  let _ := (hg.formalModule hπ).topNilpotentPointModule (CompletedIntegers K)
  have := isScalarTower_completedIntegersUniversalCover hπ hg
  have hpow (n : ℕ) (y : CompletedIntegersUniversalCover hπ hg) :
      (hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs
        (π ^ n • y) : Perfection T p) =
      (hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs
        y : Perfection T p) ^ (p ^ r) ^ n := by
    have h : Function.Semiconj (fun y : CompletedIntegersUniversalCover hπ hg ↦
        (hg.universalCoverHomeomorphTopNilpotentPerfection hπ hq φ hT hker hφ hφs
          y : Perfection T p)) (π • ·) (· ^ p ^ r) :=
      hg.coe_universalCoverHomeomorphTopNilpotentPerfection_smul hπ hq φ hT hker hφ hφs
    simpa only [smul_iterate, pow_iterate] using h.iterate_right n y
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : Kˣ, (ϖ : K) = π := ⟨Units.mk0 (π : K) hπ.coe_ne_zero, rfl⟩
  have hunits : ϖ ^ b * ϖ ^ (-((b : ℤ) - a)) = ϖ ^ a := by
    rw [← zpow_natCast, ← zpow_add, neg_sub, add_sub_cancel, zpow_natCast]
  have hscalar : (π : K) ^ b * ((ϖ ^ (-((b : ℤ) - a)) : Kˣ) : K) = (π : K) ^ a := by
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, hϖ] using congrArg Units.val hunits
  have h : π ^ b • universalCoverWeilRepresentation hπ hg w x =
      π ^ a • universalCoverGaloisRepresentation hπ hg (weilToAbsolute K w) x := by
    rw [universalCoverWeilRepresentation_apply hπ hg hϖ, hw, ← algebraMap_smul K (π ^ b),
      ← algebraMap_smul K (π ^ a), smul_smul, map_pow, map_pow,
      Algebra.algebraMap_ofSubsemiring_apply, hscalar]
  rw [← hpow, h, hpow, universalCoverGaloisRepresentation_apply,
    hg.coe_universalCoverHomeomorphTopNilpotentPerfection_mapUniversalCover hπ hq
      φ hT hker hφ hφs φ hT hker hφ hφs _ β hβ]

end Tilt

/-! ### The action on the nonzero elements of the rational Tate module -/

section Reciprocity

variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [ValuativeRel K] [IsNonarchimedeanLocalField K] {π : 𝒪[K]} {hπ : Irreducible π}
  {g : PowerSeries 𝒪[K]} {hg : IsLubinTateSeries π (Nat.card 𝓀[K]) g}

/-- **The Weil group acts on the rational Tate module through the reciprocity map**:
`w ⋆ s = rec(w) • s`. -/
theorem universalCoverWeilRepresentation_eq_lubinTateReciprocity_smul (w : WeilGroup K)
    {s : CompletedIntegersUniversalCover hπ hg}
    (hs : s ∈ completedIntegersRationalTateModule hπ hg) :
    universalCoverWeilRepresentation hπ hg w s =
      (lubinTateReciprocity hπ (w : TopologicalAbelianization (WeilGroup K)) : K) • s := by
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : Kˣ, (ϖ : K) = π := ⟨Units.mk0 (π : K) hπ.coe_ne_zero, rfl⟩
  rw [universalCoverWeilRepresentation_apply hπ hg hϖ, lubinTateReciprocity_apply hπ _ hϖ,
    weilDegreeAbelianization_mk, weilToAbsoluteAbelianization_mk,
    universalCoverGaloisRepresentation_eq_lubinTateCharacter_smul hπ _ hs, Units.val_mul, mul_smul]
  simp

/-- **The reciprocity map is characterized by the torsor**: for one nonzero element `s` of the
rational Tate module, `rec(w)` is the unique `c ∈ Kˣ` with `w ⋆ s = c • s`. -/
theorem lubinTateReciprocity_eq_iff (w : WeilGroup K)
    {s : CompletedIntegersUniversalCover hπ hg}
    (hs : s ∈ completedIntegersRationalTateModule hπ hg) (hs₀ : s ≠ 0) {c : Kˣ} :
    lubinTateReciprocity hπ (w : TopologicalAbelianization (WeilGroup K)) = c ↔
      universalCoverWeilRepresentation hπ hg w s = (c : K) • s := by
  rw [universalCoverWeilRepresentation_eq_lubinTateReciprocity_smul w hs, smul_left_inj hs₀,
    Units.val_inj]

/-- **The Weil group acts transitively** on the nonzero elements of the rational Tate module. -/
theorem exists_universalCoverWeilRepresentation_eq {s t : CompletedIntegersUniversalCover hπ hg}
    (hs : s ∈ completedIntegersRationalTateModule hπ hg) (hs₀ : s ≠ 0)
    (ht : t ∈ completedIntegersRationalTateModule hπ hg) (ht₀ : t ≠ 0) :
    ∃ w : WeilGroup K, universalCoverWeilRepresentation hπ hg w s = t := by
  obtain ⟨c, hc, -⟩ :=
    existsUnique_units_smul_eq_of_mem_completedIntegersRationalTateModule hs hs₀ ht ht₀
  obtain ⟨w, hw⟩ := (lubinTateReciprocityEquiv K).surjective c
  rw [coe_lubinTateReciprocityEquiv hπ] at hw
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective w
  exact ⟨w, ((lubinTateReciprocity_eq_iff w hs hs₀).1 hw).trans hc⟩

/-! ### Components at level `𝒪[K]ˣ` -/

/-- `w • s` and `w' • s` lie in the same component at level `𝒪[K]ˣ` exactly when `w` and `w'` have
the same degree. -/
theorem exists_unit_smul_universalCoverWeilRepresentation_eq_iff (w w' : WeilGroup K)
    {s : CompletedIntegersUniversalCover hπ hg}
    (hs : s ∈ completedIntegersRationalTateModule hπ hg) (hs₀ : s ≠ 0) :
    (∃ u : 𝒪[K]ˣ, ((u : 𝒪[K]) : K) • universalCoverWeilRepresentation hπ hg w s =
      universalCoverWeilRepresentation hπ hg w' s) ↔ weilDegree K w = weilDegree K w' := by
  simp only [universalCoverWeilRepresentation_eq_lubinTateReciprocity_smul _ hs,
    exists_unit_smul_smul_eq_iff hs₀, normalizedValuation_lubinTateReciprocity,
    weilDegreeAbelianization_mk, inv_inj]

/-- **The Weil group acts on the components at level `𝒪[K]ˣ` simply transitively through its
degree.** For nonzero elements `s` and `t` of the rational Tate module there is a unique integer `n`
such that the elements of the Weil group carrying `s` into the component of `t` are those of
degree `n`. -/
theorem existsUnique_exists_unit_smul_universalCoverWeilRepresentation_eq_iff
    {s t : CompletedIntegersUniversalCover hπ hg}
    (hs : s ∈ completedIntegersRationalTateModule hπ hg) (hs₀ : s ≠ 0)
    (ht : t ∈ completedIntegersRationalTateModule hπ hg) (ht₀ : t ≠ 0) :
    ∃! n : Multiplicative ℤ, ∀ w : WeilGroup K,
      (∃ u : 𝒪[K]ˣ, ((u : 𝒪[K]) : K) • universalCoverWeilRepresentation hπ hg w s = t) ↔
        weilDegree K w = n := by
  obtain ⟨w₀, rfl⟩ := exists_universalCoverWeilRepresentation_eq hs hs₀ ht ht₀
  refine ⟨weilDegree K w₀,
    fun w ↦ exists_unit_smul_universalCoverWeilRepresentation_eq_iff w w₀ hs hs₀, fun n hn ↦ ?_⟩
  exact ((hn w₀).1 ⟨1, by simp⟩).symm

end Reciprocity

end TauCeti.ClassFieldTheory
