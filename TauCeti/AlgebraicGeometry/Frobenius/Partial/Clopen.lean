/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Partial.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Frobenius.Partial.Fixed
import TauCeti.Topology.Clopen

/-!
# Open and closed subsets stable under a partial Frobenius

Let `k` be a finite field and `P = X ×_k Y` a product of `k`-schemes. Even if `X` and `Y` are
connected, `P` need not be: for `X = Y = Spec l` with `l / k` a field extension of degree `d`, it
consists of `d` points, permuted cyclically by the partial Frobenius `id × Frob_Y`. This file proves
that `P` becomes connected after dividing by a partial Frobenius: if `X` and `Y` are connected, an
open and closed subset of `P` stable under `id × Frob_Y` is empty or everything. Only `Y` has to be
connected for such a subset to be the preimage of an open and closed subset of `X`.

This is the statement on connected components behind Drinfeld's lemma, which identifies the finite
étale covers of `X ×_k Y` equivariant for the partial Frobenius maps.

The proof first treats an affine `Y` with connected spectrum. Over an affine open of `X`, a stable
open and closed subset is given by an idempotent function fixed by the partial Frobenius, and such a
function comes from `X` (`AlgebraicGeometry.Scheme.partialFrobenius_appLE_eq_self_iff`). For general
`Y` this is applied, with the factors exchanged, to the fibres `Spec κ(x) ×_k Y` of the projection
to `X`. The exchange is possible because the partial Frobenius maps in the two factors are inverse
to each other on points: their composite is the `q`-power Frobenius of `P`.

## Main results

* `AlgebraicGeometry.Scheme.partialFrobenius_flip_preimage_eq_self_iff`: the two partial Frobenius
  maps have the same stable sets of points.
* `AlgebraicGeometry.Scheme.isClopen_and_partialFrobenius_preimage_eq_self_iff`: for connected `Y`,
  the stable open and closed subsets of `X ×_k Y` are the preimages of those of `X`.
* `AlgebraicGeometry.Scheme.eq_empty_or_eq_univ_of_partialFrobenius_preimage_eq_self`: for connected
  `X` and `Y`, a stable open and closed subset of `X ×_k Y` is empty or everything.

## References

* V. G. Drinfeld, *Moduli varieties of `F`-sheaves*, Funct. Anal. Appl. 21 (1987), 107–122.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8, Lemmas 8.5 and 8.11.
-/

public section

open CategoryTheory Limits Topology

universe u

namespace AlgebraicGeometry.Scheme

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {P X Y : Scheme.{u}}
  {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)}
  (h : IsPullback fst snd f g) {a : ℕ} (ha : Nat.card k = p ^ a)

/-- The two partial Frobenius maps are inverse to each other on points. -/
theorem partialFrobenius_flip_apply_partialFrobenius_apply (x : P) :
    partialFrobenius h.flip ha (partialFrobenius h ha x) = x := by
  rw [← Hom.comp_apply, partialFrobenius_comp_partialFrobenius_flip, qPowerFrobenius_eq_iterated,
    iterateFrobenius_apply]

/-- A set of points is stable under one partial Frobenius if and only if it is stable under the
other. -/
theorem partialFrobenius_flip_preimage_eq_self_iff {W : Set P} :
    partialFrobenius h.flip ha ⁻¹' W = W ↔ partialFrobenius h ha ⁻¹' W = W := by
  have hl : Function.LeftInverse (partialFrobenius h.flip ha) (partialFrobenius h ha) :=
    partialFrobenius_flip_apply_partialFrobenius_apply h ha
  have hr : Function.LeftInverse (partialFrobenius h ha) (partialFrobenius h.flip ha) :=
    partialFrobenius_flip_apply_partialFrobenius_apply h.flip ha
  exact ⟨fun hW ↦ (congrArg _ hW).symm.trans (hl.preimage_preimage W),
    fun hW ↦ (congrArg _ hW).symm.trans (hr.preimage_preimage W)⟩

section Spec

variable {Ω : Type u} [CommRing Ω] [PreconnectedSpace (PrimeSpectrum Ω)] {snd : P ⟶ Spec (.of Ω)}
  {g : Spec (.of Ω) ⟶ Spec (.of k)} (h : IsPullback fst snd f g)

/-- The case of `mem_iff_mem_of_fst_eq` where `Y` is affine with connected spectrum. Over an affine
open of `X` a stable open and closed subset is given by an idempotent function fixed by the partial
Frobenius, which is a function on `X`. -/
private theorem mem_iff_mem_of_fst_eq_of_spec {W : Set P} (hW : IsClopen W)
    (hφ : partialFrobenius h ha ⁻¹' W = W) {x y : P} (hxy : fst x = fst y) : x ∈ W ↔ y ∈ W := by
  have : IsAffineHom fst := MorphismProperty.of_isPullback (P := @IsAffineHom) h.flip inferInstance
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := fst x) (U := ⊤) trivial
  have hV : IsAffineOpen (fst ⁻¹ᵁ U) := hU.preimage fst
  obtain ⟨e, he, heW⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen
    (hW.preimage hV.fromSpec.continuous)
  -- The idempotent `e` cuts out `W` over `U`.
  have mem_basicOpen {z : P} (hz : fst z ∈ U) : z ∈ P.basicOpen e ↔ z ∈ W := by
    obtain ⟨z, rfl⟩ : z ∈ Set.range hV.fromSpec := hV.range_fromSpec.symm ▸ hz
    exact (SetLike.ext_iff.mp (hV.fromSpec_preimage_basicOpen e) z).trans
      (Set.ext_iff.mp heW z).symm
  have hle : fst ⁻¹ᵁ U ≤ partialFrobenius h ha ⁻¹ᵁ fst ⁻¹ᵁ U := by
    rw [← Hom.comp_preimage, partialFrobenius_fst]
  have hfix : (partialFrobenius h ha).appLE _ _ hle e = e := by
    refine PrimeSpectrum.basicOpen_injOn_isIdempotentElem (he.map _) he ?_
    rw [← hV.fromSpec_preimage_basicOpen, ← hV.fromSpec_preimage_basicOpen, basicOpen_appLE]
    congr 1
    ext z
    refine ⟨fun hz ↦ (mem_basicOpen hz.1).mpr ?_, fun hz ↦ ⟨P.basicOpen_le e hz, ?_⟩⟩
    · exact hφ.le ((mem_basicOpen (hle hz.1)).mp hz.2)
    · exact (mem_basicOpen (hle (P.basicOpen_le e hz))).mpr
        (hφ.ge ((mem_basicOpen (P.basicOpen_le e hz)).mp hz))
  obtain ⟨c, hc⟩ := (partialFrobenius_appLE_eq_self_iff h ha U hle e).mp hfix
  rw [← mem_basicOpen hxU, ← mem_basicOpen (hxy ▸ hxU), ← hc, ← preimage_basicOpen]
  exact iff_of_eq congr($hxy ∈ X.basicOpen c)

end Spec

variable [PreconnectedSpace Y]

/-- If `Y` is connected, an open and closed subset of `X ×_k Y` stable under the partial Frobenius
in the second factor is a union of fibres of the projection to `X`. -/
private theorem mem_iff_mem_of_fst_eq {W : Set P} (hW : IsClopen W)
    (hφ : partialFrobenius h ha ⁻¹' W = W) {x y : P} (hxy : fst x = fst y) : x ∈ W ↔ y ∈ W := by
  -- The fibre of `fst` over the point `s = fst x` is `Spec κ(s) ×_k Y`.
  obtain ⟨s, hs⟩ : ∃ s, fst x = s := ⟨_, rfl⟩
  let i := X.fromSpecResidueField s
  have hi := (IsPullback.of_hasPullback i fst).paste_vert h
  have hj (z : P) (hz : fst z = s) : ∃ z', pullback.snd i fst z' = z := by
    rw [← Set.mem_range, Scheme.Pullback.range_snd]
    simp [i, hz]
  obtain ⟨x, rfl⟩ := hj x hs
  obtain ⟨y, rfl⟩ := hj y (hxy.symm.trans hs)
  -- On the fibre, stability under the Frobenius of `Y` is stability under that of `κ(s)`.
  have hstable : partialFrobenius hi.flip ha ⁻¹' (pullback.snd i fst ⁻¹' W) =
      pullback.snd i fst ⁻¹' W := by
    rw [partialFrobenius_flip_preimage_eq_self_iff hi ha, partialFrobenius_paste_vert h ha i]
    ext z
    rw [Set.mem_preimage, Set.mem_preimage, ← Hom.comp_apply, pullback.mapSnd_snd, Hom.comp_apply,
      ← Set.mem_preimage, hφ, Set.mem_preimage]
  have hW' := hW.preimage (pullback.snd i fst).continuous
  have : Flat (pullback.snd i fst ≫ snd) := MorphismProperty.of_isPullback hi inferInstance
  have : Surjective (pullback.snd i fst ≫ snd) := MorphismProperty.of_isPullback hi inferInstance
  have : UniversallyOpen (pullback.snd i fst ≫ snd) :=
    MorphismProperty.of_isPullback hi inferInstance
  obtain ⟨W₀, hW₀, hW₀W⟩ := ((Hom.isOpenMap _).isQuotientMap (Hom.continuous _)
    (Hom.surjective _)).exists_isClopen_preimage_eq hW'
      fun x y ↦ mem_iff_mem_of_fst_eq_of_spec ha hi.flip hW' hstable
  -- As `Y` is connected, `W` contains all or nothing of the fibre.
  rw [← Set.mem_preimage, ← Set.mem_preimage, ← hW₀W]
  obtain rfl | rfl := isClopen_iff.mp hW₀ <;> simp

/-- **Open and closed subsets stable under a partial Frobenius.** Let `X` and `Y` be schemes over a
finite field `k`, with `Y` connected. The open and closed subsets of `X ×_k Y` stable under the
partial Frobenius `id × Frob_Y` are the preimages of the open and closed subsets of `X`. -/
theorem isClopen_and_partialFrobenius_preimage_eq_self_iff {W : Set P} :
    IsClopen W ∧ partialFrobenius h ha ⁻¹' W = W ↔ ∃ W₀, IsClopen W₀ ∧ fst ⁻¹' W₀ = W := by
  constructor
  · rintro ⟨hW, hφ⟩
    cases isEmpty_or_nonempty Y with
    | inl hY =>
      have : IsEmpty P := Function.isEmpty snd
      exact ⟨∅, isClopen_empty, Subsingleton.elim _ _⟩
    | inr hY =>
      have : Surjective g := ⟨Function.surjective_to_subsingleton _⟩
      have : UniversallyOpen fst := MorphismProperty.of_isPullback h.flip inferInstance
      have : Surjective fst := MorphismProperty.of_isPullback h.flip inferInstance
      exact (fst.isOpenMap.isQuotientMap fst.continuous fst.surjective).exists_isClopen_preimage_eq
        hW fun x y ↦ mem_iff_mem_of_fst_eq h ha hW hφ
  · rintro ⟨W₀, hW₀, rfl⟩
    refine ⟨hW₀.preimage fst.continuous, ?_⟩
    ext z
    rw [Set.mem_preimage, Set.mem_preimage, ← Hom.comp_apply, partialFrobenius_fst,
      Set.mem_preimage]

/-- **The quotient of a product by a partial Frobenius is connected.** If `X` and `Y` are connected
schemes over a finite field `k`, an open and closed subset of `X ×_k Y` stable under the partial
Frobenius `id × Frob_Y` is empty or everything. -/
theorem eq_empty_or_eq_univ_of_partialFrobenius_preimage_eq_self [PreconnectedSpace X] {W : Set P}
    (hW : IsClopen W) (hφ : partialFrobenius h ha ⁻¹' W = W) : W = ∅ ∨ W = Set.univ := by
  obtain ⟨W₀, hW₀, rfl⟩ :=
    (isClopen_and_partialFrobenius_preimage_eq_self_iff h ha).mp ⟨hW, hφ⟩
  obtain rfl | rfl := isClopen_iff.mp hW₀ <;> simp

end AlgebraicGeometry.Scheme
