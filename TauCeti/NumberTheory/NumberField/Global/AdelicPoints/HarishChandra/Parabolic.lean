/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.HarishChandra.Basic

/-!
# The Harish-Chandra map along a parabolic subgroup

Let `K` be a number field, `G = Spec H` an affine group scheme over `K` and `P = Spec HP` a closed
subgroup scheme, given by a surjective coordinate map `φ : H → HP`. Let `C` be a compact subgroup
of `G(𝔸_K)` with `G(𝔸_K) = P(𝔸_K) C`, the **Iwasawa decomposition**. The Harish-Chandra map
`H_P : P(𝔸_K) → a_P` then extends uniquely to a right `C`-invariant map
```
H_P : G(𝔸_K) → a_P,    H_P(p c) = H_P(p)    (p ∈ P(𝔸_K), c ∈ C),
```
because `H_P` vanishes on the compact group `P(𝔸_K) ∩ C`. Here `a_P = Hom_ℤ(X*_K(P), ℝ)` is
`TauCeti.RealCharacterSpace K HP`, so that `⟨H_P(p c), χ⟩ = log ‖χ(p)‖` for a rational character
`χ` of `P`. The main case is that of a parabolic subgroup `P` of a reductive group `G` and an
admissible maximal compact subgroup `C`; the arguments use nothing about `P` and `C` beyond the
Iwasawa decomposition.

The map depends on `C`, which is an explicit argument of
`TauCeti.AdelicPoints.parabolicHarishChandra`. It satisfies `H_P(p x) = H_P(p) + H_P(x)` for
`p ∈ P(𝔸_K)`, but it is in general not a homomorphism on `G(𝔸_K)`. It is invariant under left
translation by `P(K)`, by the product formula. When the group of rational characters of `P` is
finitely generated, `H_P` is continuous, and replacing `C` by another compact subgroup `C'` with
`G(𝔸_K) = P(𝔸_K) C'`, or `x` by `x d` with `d` in a compact set, changes `H_P(x)` by an element of
a fixed compact subset of `a_P`.

## Main declarations

* `TauCeti.AdelicPoints.parabolicHarishChandra`: the map `H_P : G(𝔸_K) → a_P`.
* `TauCeti.AdelicPoints.parabolicHarishChandra_mapDomain_mul_of_mem`: `H_P(p c) = H_P(p)`.
* `TauCeti.AdelicPoints.parabolicHarishChandra_unique`: this formula characterizes `H_P`.
* `TauCeti.AdelicPoints.parabolicHarishChandra_mapDomain_mul`: `H_P(p x) = H_P(p) + H_P(x)`.
* `TauCeti.AdelicPoints.parabolicHarishChandra_mapDomain_diagonal_mul`: `H_P(γ x) = H_P(x)` for
  `γ ∈ P(K)`.
* `TauCeti.AdelicPoints.continuous_parabolicHarishChandra`: `H_P` is continuous, given
  `G(𝔸_K) = P(𝔸_K) C` and finitely generated characters.
* `TauCeti.AdelicPoints.parabolicHarishChandra_eq_zero_iff`: `H_P(x) = 0` exactly for
  `x ∈ P(𝔸_K)^1 C`.
* `TauCeti.AdelicPoints.map_parabolicHarishChandra`: naturality in `(G, P, C)`, which for
  `P₁ ⊆ P₂` and a fixed `C` says that `H_{P₂}` is the image of `H_{P₁}` in `a_{P₂}`.
* `TauCeti.AdelicPoints.exists_isCompact_forall_parabolicHarishChandra_mul_sub_mem`: bounded
  dependence on `C` and on right translation by a compact set, for finitely generated characters.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §4, p. 24.
-/

public section

noncomputable section

open IsDedekindDomain NumberField Topology
open scoped NNReal Pointwise

namespace TauCeti.AdelicPoints

open GlobalNumberFields

variable {K H HP : Type*} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [CommRing HP] [HopfAlgebra K HP]

/-- The **Harish-Chandra map along a subgroup** `H_P : G(𝔸_K) → a_P`, for a closed subgroup `P` of
`G` with coordinate map `φ` and a compact subgroup `C` of `G(𝔸_K)`. It sends `p c`, with
`p ∈ P(𝔸_K)` and `c ∈ C`, to the value at `p` of the Harish-Chandra map of `P`
(`TauCeti.AdelicPoints.parabolicHarishChandra_mapDomain_mul_of_mem`), and it has the junk value
`0` outside `P(𝔸_K) C`. -/
def parabolicHarishChandra (φ : H →ₐc[K] HP) (C : Subgroup (AdelicPoints (𝓞 K) K H))
    (x : AdelicPoints (𝓞 K) K H) : RealCharacterSpace K HP :=
  Function.extend
    (fun p : AdelicPoints (𝓞 K) K HP ↦ (φ.mapDomain p : AdelicPoints (𝓞 K) K H ⧸ C))
    (fun p ↦ (harishChandra K HP p).toAdd) 0 x

variable {φ : H →ₐc[K] HP} {C : Subgroup (AdelicPoints (𝓞 K) K H)}

/-- The map `H_P` is the extension of the Harish-Chandra map of `P` along `P(𝔸_K) → G(𝔸_K) ⧸ C`. -/
theorem parabolicHarishChandra_def (x : AdelicPoints (𝓞 K) K H) :
    parabolicHarishChandra φ C x =
      Function.extend
        (fun p : AdelicPoints (𝓞 K) K HP ↦ (φ.mapDomain p : AdelicPoints (𝓞 K) K H ⧸ C))
        (fun p ↦ (harishChandra K HP p).toAdd) 0 x :=
  (rfl)

/-- The map `H_P` is zero outside `P(𝔸_K) C`. -/
theorem parabolicHarishChandra_eq_zero_of_notMem {x : AdelicPoints (𝓞 K) K H}
    (hx : x ∉ ((φ.mapDomain (A := AdeleRing (𝓞 K) K)).range : Set (AdelicPoints (𝓞 K) K H)) *
      (C : Set (AdelicPoints (𝓞 K) K H))) :
    parabolicHarishChandra φ C x = 0 := by
  rw [parabolicHarishChandra_def, Function.extend_apply', Pi.zero_apply]
  rintro ⟨q, hq⟩
  exact hx ⟨_, ⟨q, rfl⟩, _, QuotientGroup.eq.1 hq, mul_inv_cancel_left _ _⟩

/-- The map `H_P` is invariant under right translation by `C`. -/
@[simp]
theorem parabolicHarishChandra_mul_of_mem (x : AdelicPoints (𝓞 K) K H)
    {c : AdelicPoints (𝓞 K) K H} (hc : c ∈ C) :
    parabolicHarishChandra φ C (x * c) = parabolicHarishChandra φ C x := by
  rw [parabolicHarishChandra_def, parabolicHarishChandra_def, QuotientGroup.mk_mul_of_mem x hc]

/-- The map `H_P` extends the Harish-Chandra map of `P`. -/
theorem parabolicHarishChandra_mapDomain (hφ : Function.Surjective φ)
    (hC : IsCompact (C : Set (AdelicPoints (𝓞 K) K H))) (p : AdelicPoints (𝓞 K) K HP) :
    parabolicHarishChandra φ C (φ.mapDomain p) = (harishChandra K HP p).toAdd := by
  have hfac : Function.FactorsThrough (fun p ↦ (harishChandra K HP p).toAdd)
      fun p ↦ (φ.mapDomain p : AdelicPoints (𝓞 K) K H ⧸ C) := by
    intro p q hpq
    -- If `p C = q C`, then `p⁻¹ q` lies in the compact subgroup `P(𝔸_K) ∩ C`.
    have h : p⁻¹ * q ∈ C.comap φ.mapDomain := by
      rw [Subgroup.mem_comap, map_mul, map_inv]
      exact QuotientGroup.eq.1 hpq
    have := harishChandra_eq_one_of_isCompact
      ((φ.isClosedEmbedding_mapDomain_of_surjective hφ).isCompact_preimage hC) h
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact congrArg _ this
  exact (parabolicHarishChandra_def _).trans (hfac.extend_apply 0 p)

/-- **The defining formula of `H_P`**: `H_P(p c) = H_P(p)` for `p ∈ P(𝔸_K)` and `c ∈ C`. -/
theorem parabolicHarishChandra_mapDomain_mul_of_mem (hφ : Function.Surjective φ)
    (hC : IsCompact (C : Set (AdelicPoints (𝓞 K) K H))) (p : AdelicPoints (𝓞 K) K HP)
    {c : AdelicPoints (𝓞 K) K H} (hc : c ∈ C) :
    parabolicHarishChandra φ C (φ.mapDomain p * c) = (harishChandra K HP p).toAdd := by
  rw [parabolicHarishChandra_mul_of_mem _ hc, parabolicHarishChandra_mapDomain hφ hC]

/-- The pairing of `H_P(p c)` with a rational character `χ` of `P` is `log ‖χ(p)‖`. -/
theorem parabolicHarishChandra_mapDomain_mul_of_mem_apply (hφ : Function.Surjective φ)
    (hC : IsCompact (C : Set (AdelicPoints (𝓞 K) K H))) (p : AdelicPoints (𝓞 K) K HP)
    {c : AdelicPoints (𝓞 K) K H} (hc : c ∈ C) (χ : GroupLike K HP) :
    parabolicHarishChandra φ C (φ.mapDomain p * c) χ =
      Real.log (ideleNorm (χ.characterValue (AdeleRing (𝓞 K) K) p) : ℝ≥0) := by
  rw [parabolicHarishChandra_mapDomain_mul_of_mem hφ hC p hc, harishChandra_apply]

/-- The map `H_P` is zero on `C`. -/
theorem parabolicHarishChandra_eq_zero_of_mem (hφ : Function.Surjective φ)
    (hC : IsCompact (C : Set (AdelicPoints (𝓞 K) K H))) {c : AdelicPoints (𝓞 K) K H}
    (hc : c ∈ C) : parabolicHarishChandra φ C c = 0 := by
  simpa only [map_one, one_mul, toAdd_one] using
    parabolicHarishChandra_mapDomain_mul_of_mem hφ hC 1 hc

/-- The map `H_P` is zero at the identity. -/
theorem parabolicHarishChandra_one (hφ : Function.Surjective φ)
    (hC : IsCompact (C : Set (AdelicPoints (𝓞 K) K H))) : parabolicHarishChandra φ C 1 = 0 :=
  parabolicHarishChandra_eq_zero_of_mem hφ hC C.one_mem

/-- For `P = G` the map `H_P` is the Harish-Chandra map of `G`, for every compact `C`. -/
theorem parabolicHarishChandra_id (hC : IsCompact (C : Set (AdelicPoints (𝓞 K) K H)))
    (x : AdelicPoints (𝓞 K) K H) :
    parabolicHarishChandra (BialgHom.id K H) C x = (harishChandra K H x).toAdd := by
  simpa only [BialgHom.mapDomain_id, MonoidHom.id_apply] using
    parabolicHarishChandra_mapDomain (φ := BialgHom.id K H) Function.surjective_id hC x

/-- The map `H_P` is invariant under left translation by the norm-one subgroup `P(𝔸_K)^1`. -/
theorem parabolicHarishChandra_mapDomain_mul_of_mem_normOne (hφ : Function.Surjective φ)
    (hC : IsCompact (C : Set (AdelicPoints (𝓞 K) K H))) {p : AdelicPoints (𝓞 K) K HP}
    (hp : p ∈ normOne K HP) (x : AdelicPoints (𝓞 K) K H) :
    parabolicHarishChandra φ C (φ.mapDomain p * x) = parabolicHarishChandra φ C x := by
  rw [← ker_harishChandra, MonoidHom.mem_ker] at hp
  by_cases hx : x ∈ ((φ.mapDomain (A := AdeleRing (𝓞 K) K)).range :
      Set (AdelicPoints (𝓞 K) K H)) * (C : Set (AdelicPoints (𝓞 K) K H))
  · obtain ⟨_, ⟨q, rfl⟩, c, hc, rfl⟩ := hx
    rw [← mul_assoc, ← map_mul, parabolicHarishChandra_mapDomain_mul_of_mem hφ hC _ hc,
      parabolicHarishChandra_mapDomain_mul_of_mem hφ hC _ hc, map_mul, hp, one_mul]
  · -- Outside `P(𝔸_K) C` both sides are the junk value.
    rw [parabolicHarishChandra_eq_zero_of_notMem hx, parabolicHarishChandra_eq_zero_of_notMem]
    intro h
    obtain ⟨_, ⟨q, rfl⟩, c, hc, hq⟩ := Set.mem_mul.1 h
    refine hx (Set.mem_mul.2 ⟨_, ⟨p⁻¹ * q, rfl⟩, c, hc, ?_⟩)
    rw [map_mul, map_inv, mul_assoc, hq, inv_mul_cancel_left]

/-- **Invariance under rational points.** The map `H_P` is invariant under left translation by
`P(K)`. -/
theorem parabolicHarishChandra_mapDomain_diagonal_mul (hφ : Function.Surjective φ)
    (hC : IsCompact (C : Set (AdelicPoints (𝓞 K) K H))) (γ : WithConv (HP →ₐ[K] K))
    (x : AdelicPoints (𝓞 K) K H) :
    parabolicHarishChandra φ C (φ.mapDomain (diagonal (𝓞 K) K HP γ) * x) =
      parabolicHarishChandra φ C x :=
  parabolicHarishChandra_mapDomain_mul_of_mem_normOne hφ hC (diagonal_mem_normOne γ) x

/-! ### Consequences of the Iwasawa decomposition -/

section Iwasawa

variable (hG : ((φ.mapDomain (A := AdeleRing (𝓞 K) K)).range : Set (AdelicPoints (𝓞 K) K H)) *
  (C : Set (AdelicPoints (𝓞 K) K H)) = Set.univ)

include hG

/-- Given `G(𝔸_K) = P(𝔸_K) C`, every adelic point `x` of `G` is `p c` with `p ∈ P(𝔸_K)`, `c ∈ C`
and `H_P(x) = H_P(p)`. For the representative `p` of `x C` chosen in the definition of `H_P` this
needs no compactness of `C`. -/
private theorem exists_mapDomain_mul_eq (x : AdelicPoints (𝓞 K) K H) :
    ∃ p : AdelicPoints (𝓞 K) K HP, ∃ c ∈ C, φ.mapDomain p * c = x ∧
      parabolicHarishChandra φ C x = (harishChandra K HP p).toAdd := by
  have hx : ∃ p : AdelicPoints (𝓞 K) K HP,
      (φ.mapDomain p : AdelicPoints (𝓞 K) K H ⧸ C) = x := by
    obtain ⟨_, ⟨p, rfl⟩, c, hc, rfl⟩ := Set.mem_mul.1 (hG ▸ Set.mem_univ x)
    exact ⟨p, (QuotientGroup.mk_mul_of_mem _ hc).symm⟩
  refine ⟨hx.choose, _, QuotientGroup.eq.1 hx.choose_spec, mul_inv_cancel_left _ _, ?_⟩
  classical rw [parabolicHarishChandra_def, Function.extend_def, dite_eq_left hx]

/-- **Uniqueness of `H_P`.** Given `G(𝔸_K) = P(𝔸_K) C`, the map `H_P` is the only one with
`H_P(p c) = H_P(p)` for `p ∈ P(𝔸_K)` and `c ∈ C`. -/
theorem parabolicHarishChandra_unique
    {f : AdelicPoints (𝓞 K) K H → RealCharacterSpace K HP}
    (hf : ∀ p, ∀ c ∈ C, f (φ.mapDomain p * c) = (harishChandra K HP p).toAdd) :
    f = parabolicHarishChandra φ C := by
  ext1 x
  obtain ⟨p, c, hc, rfl, hp⟩ := exists_mapDomain_mul_eq hG x
  rw [hf p c hc, hp]

/-- **Left equivariance.** Given `G(𝔸_K) = P(𝔸_K) C`, `H_P(p x) = H_P(p) + H_P(x)` for
`p ∈ P(𝔸_K)` and `x ∈ G(𝔸_K)`. -/
theorem parabolicHarishChandra_mapDomain_mul (hφ : Function.Surjective φ)
    (hC : IsCompact (C : Set (AdelicPoints (𝓞 K) K H))) (p : AdelicPoints (𝓞 K) K HP)
    (x : AdelicPoints (𝓞 K) K H) :
    parabolicHarishChandra φ C (φ.mapDomain p * x) =
      (harishChandra K HP p).toAdd + parabolicHarishChandra φ C x := by
  obtain ⟨q, c, hc, rfl, hq⟩ := exists_mapDomain_mul_eq hG x
  rw [hq, ← mul_assoc, ← map_mul, parabolicHarishChandra_mapDomain_mul_of_mem hφ hC _ hc, map_mul,
    toAdd_mul]

/-- **Continuity of `H_P`.** Given `G(𝔸_K) = P(𝔸_K) C`, the map `H_P` is continuous when the
group of rational characters of `P` is finitely generated. -/
theorem continuous_parabolicHarishChandra [Group.FG (GroupLike K HP)]
    (hφ : Function.Surjective φ) (hC : IsCompact (C : Set (AdelicPoints (𝓞 K) K H))) :
    Continuous (parabolicHarishChandra φ C) := by
  -- The map `P(𝔸_K) → G(𝔸_K) ⧸ C` is a closed continuous surjection, hence a quotient map.
  have hq : IsQuotientMap
      fun p : AdelicPoints (𝓞 K) K HP ↦ (φ.mapDomain p : AdelicPoints (𝓞 K) K H ⧸ C) := by
    have he := φ.isClosedEmbedding_mapDomain_of_surjective (R := AdeleRing (𝓞 K) K) hφ
    refine ((QuotientGroup.isClosedMap_coe hC).comp he.isClosedMap).isQuotientMap
      (QuotientGroup.continuous_mk.comp he.continuous) fun y ↦ ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨p, c, hc, rfl, -⟩ := exists_mapDomain_mul_eq hG x
    exact ⟨p, (QuotientGroup.mk_mul_of_mem _ hc).symm⟩
  -- By right invariance `H_P` factors through a map `F` on `G(𝔸_K) ⧸ C`.
  obtain ⟨F, hF⟩ : ∃ F : AdelicPoints (𝓞 K) K H ⧸ C → RealCharacterSpace K HP,
      ∀ x : AdelicPoints (𝓞 K) K H, parabolicHarishChandra φ C x = F x :=
    ⟨_, parabolicHarishChandra_def⟩
  refine (Continuous.comp (hq.continuous_iff.2 ?_) QuotientGroup.continuous_mk).congr
    fun x ↦ (hF x).symm
  refine (continuous_toAdd.comp (continuous_harishChandra K HP)).congr fun p ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, ← hF, parabolicHarishChandra_mapDomain hφ hC]

/-- **The zeros of `H_P`**: given `G(𝔸_K) = P(𝔸_K) C`, `H_P(x) = 0` exactly when
`x ∈ P(𝔸_K)^1 C`. -/
theorem parabolicHarishChandra_eq_zero_iff (hφ : Function.Surjective φ)
    (hC : IsCompact (C : Set (AdelicPoints (𝓞 K) K H))) {x : AdelicPoints (𝓞 K) K H} :
    parabolicHarishChandra φ C x = 0 ↔
      x ∈ ((normOne K HP).map φ.mapDomain : Set (AdelicPoints (𝓞 K) K H)) * (C : Set _) := by
  constructor
  · intro hx
    obtain ⟨p, c, hc, rfl, hp⟩ := exists_mapDomain_mul_eq hG x
    rw [hp, toAdd_eq_zero] at hx
    refine Set.mul_mem_mul (Subgroup.mem_map_of_mem _ ?_) hc
    rwa [← ker_harishChandra, MonoidHom.mem_ker]
  · rintro ⟨_, ⟨p, hp, rfl⟩, c, hc, rfl⟩
    exact (parabolicHarishChandra_mapDomain_mul_of_mem_normOne hφ hC hp c).trans
      (parabolicHarishChandra_eq_zero_of_mem hφ hC hc)

/-- **Naturality of `H_P`.** Let `G → G'` be a homomorphism with coordinate map `f`, taking the
subgroup `P` into `P'` through the coordinate map `g`, and the subgroup `C` into the compact
subgroup `C'`. Given `G(𝔸_K) = P(𝔸_K) C`, the induced map `a_P → a_{P'}` takes `H_P(x)` to
`H_{P'}` of the image of `x`.

For `G = G'` and `C = C'` this is transitivity: for `P ⊆ P'`, the restriction of `H_P(x)` to the
characters of `P'` is `H_{P'}(x)`. -/
theorem map_parabolicHarishChandra {H' HP' : Type*} [CommRing H'] [HopfAlgebra K H']
    [CommRing HP'] [HopfAlgebra K HP'] {φ' : H' →ₐc[K] HP'}
    {C' : Subgroup (AdelicPoints (𝓞 K) K H')} {f : H' →ₐc[K] H} {g : HP' →ₐc[K] HP}
    (hfg : φ.comp f = g.comp φ') (hCC' : C ≤ C'.comap f.mapDomain)
    (hφ' : Function.Surjective φ') (hC' : IsCompact (C' : Set (AdelicPoints (𝓞 K) K H')))
    (x : AdelicPoints (𝓞 K) K H) :
    RealCharacterSpace.map g (parabolicHarishChandra φ C x) =
      parabolicHarishChandra φ' C' (f.mapDomain x) := by
  obtain ⟨p, c, hc, rfl, hpc⟩ := exists_mapDomain_mul_eq hG x
  have hp : f.mapDomain (φ.mapDomain p) = φ'.mapDomain (g.mapDomain p) := by
    rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
      ← BialgHom.mapDomain_comp, hfg]
  rw [map_mul, hp, parabolicHarishChandra_mapDomain_mul_of_mem hφ' hC' _ (hCC' hc), hpc,
    harishChandra_mapDomain, toAdd_ofAdd]

/-- Let `G(𝔸_K) = P(𝔸_K) C = P(𝔸_K) C'` for a subgroup `C` and a compact subgroup `C'`. The
difference of `H_P(x d)`, formed with `C'`, and `H_P(x)`, formed with `C`, is a value of the former
at a point of `C d`. -/
theorem parabolicHarishChandra_mul_sub_mem_image
    {C' : Subgroup (AdelicPoints (𝓞 K) K H)}
    (hG' : ((φ.mapDomain (A := AdeleRing (𝓞 K) K)).range : Set (AdelicPoints (𝓞 K) K H)) *
      (C' : Set (AdelicPoints (𝓞 K) K H)) = Set.univ)
    (hφ : Function.Surjective φ) (hC' : IsCompact (C' : Set (AdelicPoints (𝓞 K) K H)))
    (x d : AdelicPoints (𝓞 K) K H) :
    parabolicHarishChandra φ C' (x * d) - parabolicHarishChandra φ C x ∈
      parabolicHarishChandra φ C' '' ((C : Set (AdelicPoints (𝓞 K) K H)) * {d}) := by
  obtain ⟨p, c, hc, rfl, hp⟩ := exists_mapDomain_mul_eq hG x
  refine ⟨c * d, Set.mul_mem_mul hc rfl, ?_⟩
  rw [hp, mul_assoc, parabolicHarishChandra_mapDomain_mul hG' hφ hC', add_sub_cancel_left]

/-- **Bounded dependence on `C` and on right translation.** Suppose that the group of rational
characters of `P` is finitely generated. Let `C` and `C'` be compact subgroups with
`G(𝔸_K) = P(𝔸_K) C = P(𝔸_K) C'`, and `D` a compact subset of `G(𝔸_K)`. Then the difference of
`H_P(x d)`, formed with `C'`, and `H_P(x)`, formed with `C`, stays in a compact subset of `a_P` for
all `x ∈ G(𝔸_K)` and `d ∈ D`. -/
theorem exists_isCompact_forall_parabolicHarishChandra_mul_sub_mem [Group.FG (GroupLike K HP)]
    {C' : Subgroup (AdelicPoints (𝓞 K) K H)}
    (hG' : ((φ.mapDomain (A := AdeleRing (𝓞 K) K)).range : Set (AdelicPoints (𝓞 K) K H)) *
      (C' : Set (AdelicPoints (𝓞 K) K H)) = Set.univ)
    (hφ : Function.Surjective φ) (hC : IsCompact (C : Set (AdelicPoints (𝓞 K) K H)))
    (hC' : IsCompact (C' : Set (AdelicPoints (𝓞 K) K H)))
    {D : Set (AdelicPoints (𝓞 K) K H)} (hD : IsCompact D) :
    ∃ B : Set (RealCharacterSpace K HP), IsCompact B ∧ ∀ x, ∀ d ∈ D,
      parabolicHarishChandra φ C' (x * d) - parabolicHarishChandra φ C x ∈ B :=
  ⟨parabolicHarishChandra φ C' '' (C * D),
    (hC.mul hD).image (continuous_parabolicHarishChandra hG' hφ hC'), fun x d hd ↦
    Set.image_mono (Set.mul_subset_mul_left (Set.singleton_subset_iff.2 hd))
      (parabolicHarishChandra_mul_sub_mem_image hG hG' hφ hC' x d)⟩

end Iwasawa

end TauCeti.AdelicPoints
