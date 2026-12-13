/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MaxCompact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.FiniteIwasawa
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.InfiniteIwasawa
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct

/-!
# The Iwasawa decomposition of the adelic unitary group

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity,
`V = (J, x)` and `V₀ = (J₀, x₀)` hermitian spaces with adelic frames of signs `s` and `s₀`, and
`D = (k, l, ι)` a rational isotropic splitting of `J` over `J₀` along `p`, with archimedean and
finite adelic frames `TauCeti.IsotropicSplitting.infiniteSplitting` and
`TauCeti.IsotropicSplitting.finiteSplitting`. Let `K_max = K_∞(s) × K₀` be the standard compact
subgroup of `G(s)` (`TauCeti.adelicUnitaryGroup.maxCompact`, compact by
`TauCeti.adelicUnitaryGroup.isCompact_maxCompact`). This file proves the Iwasawa decomposition
`G(s) = P K_max` for the parabolic subgroup `P` stabilising the span of the adelic frame `k`.

## Main results

* `TauCeti.IsotropicSplitting.exists_mem_maxCompact_mul_mul_k_eq_k_mul`: for every ranking `wt` of
  the frame by a preorder and every `g ∈ G(s)` there is `κ ∈ K_max` such that `g κ` carries the
  adelic frame `k` to `k b`, with `b = (b_∞, b_f) ∈ GL_p(𝔸)` block upper triangular for `wt`.
* `TauCeti.IsotropicSplitting.exists_mem_maxCompact_mul_eq_adelicUnipotent_mul_adelicLevi`: for a
  unit `j` of `E` with `star j = -j`, moreover `g κ = n(c, z) m(b, g₀)` is an adelic unipotent
  element (`TauCeti.IsotropicSplitting.adelicUnipotent`) times the adelic Levi element
  (`TauCeti.IsotropicSplitting.adelicLevi`) of the same `b` and some `g₀ ∈ G(s₀)`.

## Method

Both statements are glued from their archimedean and finite components:
`TauCeti.IsotropicSplitting.exists_mem_infiniteAdelicUnitaryGroup_maxCompact_mul_mul_k_eq_k_mul`
and `TauCeti.IsotropicSplitting.exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul`, and
their Levi versions. The compact elements are glued by
`TauCeti.adelicUnitaryGroup.maxCompactEquiv`, the core elements by
`TauCeti.adelicUnitaryGroup.prodEquiv`.

## Provenance

`New.Space.Splitting.iwasawa` in `src/Lib/Adelic/Witt/IwasawaDecomposition.lean` of grh-lean
(https://github.com/lsernau/grh-lean, revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC), where the adele ring is a single ring; here the archimedean and finite components are
treated separately and glued.

## References

* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), part 1,
  §§3.3.2, 3.8.1.
-/

public section

open Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p α : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] [Preorder α] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀}

/-- **The Iwasawa decomposition of the adelic unitary group.** Let `E` contain a primitive fourth
and a primitive seventh root of unity, and let `D` be a rational isotropic splitting of `V` over
`V₀` along `p`. For every ranking `wt` of the frame by a preorder and every `g ∈ G(s)` there is
`κ ∈ K_max` such that `g κ` carries the adelic frame `k` to `k b`, componentwise at the infinite
and at the finite places, for some `b = (b_∞, b_f) ∈ GL_p(𝔸)` block upper triangular for `wt`. -/
theorem exists_mem_maxCompact_mul_mul_k_eq_k_mul {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (D : IsotropicSplitting V.gram V₀.gram p) (wt : p → α) (g : adelicUnitaryGroup E s) :
    ∃ κ ∈ adelicUnitaryGroup.maxCompact E s, ∃ b : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E],
      (b.1 : Matrix p p (InfiniteAdeleRing E)).BlockTriangular wt ∧
      (b.2 : Matrix p p 𝔸ᶠ[E]).BlockTriangular wt ∧
      (((g * κ : adelicUnitaryGroup E s) : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).1 :
        Matrix n n (InfiniteAdeleRing E)) * D.infiniteSplitting.k =
          D.infiniteSplitting.k * (b.1 : Matrix p p (InfiniteAdeleRing E)) ∧
      (((g * κ : adelicUnitaryGroup E s) : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]).2 :
        Matrix n n 𝔸ᶠ[E]) * D.finiteSplitting.k =
          D.finiteSplitting.k * (b.2 : Matrix p p 𝔸ᶠ[E]) := by
  obtain ⟨κi, hκi, bi, hbi, hi⟩ :=
    D.infiniteSplitting.exists_mem_infiniteAdelicUnitaryGroup_maxCompact_mul_mul_k_eq_k_mul wt
      (adelicUnitaryGroup.infinitePart E s g)
  obtain ⟨κf, hκf, bf, hbf, hf⟩ :=
    D.finiteSplitting.exists_mem_integralAdelicUnitaryGroup_mul_mul_k_eq_k_mul h₄ h₇ wt
      (adelicUnitaryGroup.finitePart E s g)
  refine ⟨_, ((adelicUnitaryGroup.maxCompactEquiv E s).symm (⟨κi, hκi⟩, ⟨κf, hκf⟩)).property,
    (bi, bf), hbi, hbf, ?_, ?_⟩
  · simpa only [Subgroup.coe_mul, Prod.fst_mul, adelicUnitaryGroup.coe_maxCompactEquiv_symm,
      adelicUnitaryGroup.coe_infinitePart] using hi
  · simpa only [Subgroup.coe_mul, Prod.snd_mul, adelicUnitaryGroup.coe_maxCompactEquiv_symm,
      adelicUnitaryGroup.coe_finitePart] using hf

/-- **The Iwasawa decomposition of the adelic unitary group, with the Levi decomposition.** Under
the hypotheses of `exists_mem_maxCompact_mul_mul_k_eq_k_mul`, for a unit `j` of `E` with
`star j = -j`, every `g ∈ G(s)` has a right translate `g κ`, `κ ∈ K_max`, that is the product
`n(c, z) m(b, g₀)` of an adelic unipotent element and the adelic Levi element of some
`b ∈ GL_p(𝔸)` block upper triangular for `wt` and some `g₀ ∈ G(s₀)`. -/
theorem exists_mem_maxCompact_mul_eq_adelicUnipotent_mul_adelicLevi {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
    (D : IsotropicSplitting V.gram V₀.gram p) {j : Eˣ} (hj : star (j : E) = -j) (wt : p → α)
    (g : adelicUnitaryGroup E s) :
    ∃ κ ∈ adelicUnitaryGroup.maxCompact E s, ∃ b : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E],
      (b.1 : Matrix p p (InfiniteAdeleRing E)).BlockTriangular wt ∧
      (b.2 : Matrix p p 𝔸ᶠ[E]).BlockTriangular wt ∧
      ∃ (c : Matrix n₀ p (InfiniteAdeleRing E) × Matrix n₀ p 𝔸ᶠ[E])
        (z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E]) (g₀ : adelicUnitaryGroup E s₀),
        g * κ = D.adelicUnipotent hj c z * D.adelicLevi (b, g₀) := by
  obtain ⟨κi, hκi, bi, hbi, ci, zi, gi, hi⟩ :=
    D.infiniteSplitting.exists_mem_infiniteAdelicUnitaryGroup_maxCompact_mul_eq_unipotent_mul_levi
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj) wt (adelicUnitaryGroup.infinitePart E s g)
  obtain ⟨κf, hκf, bf, hbf, cf, zf, gf, hf⟩ :=
    D.finiteSplitting.exists_mem_integralAdelicUnitaryGroup_mul_eq_unipotent_mul_levi h₄ h₇
      (Units.star_coe_map_eq_neg algebraMap_star_comm hj) wt (adelicUnitaryGroup.finitePart E s g)
  -- The finite core element `g_f`, read in `G_f` and back in the unitary group of `1_{n₀}`.
  have hgf : MulEquiv.subgroupCongr unitaryGroupOf_one.symm
      (MulEquiv.subgroupCongr unitaryGroupOf_one gf) = gf :=
    Subtype.ext (by simp only [MulEquiv.subgroupCongr_apply])
  refine ⟨_, ((adelicUnitaryGroup.maxCompactEquiv E s).symm (⟨κi, hκi⟩, ⟨κf, hκf⟩)).property,
    (bi, bf), hbi, hbf, (ci, cf), (zi, zf),
    (adelicUnitaryGroup.prodEquiv E s₀).symm (gi, MulEquiv.subgroupCongr unitaryGroupOf_one gf),
    Subtype.ext (Prod.ext ?_ ?_)⟩
  · simpa only [Subgroup.coe_mul, Prod.fst_mul, adelicUnitaryGroup.coe_maxCompactEquiv_symm,
      adelicUnitaryGroup.coe_infinitePart, adelicUnipotent_fst, adelicLevi_fst,
      adelicUnitaryGroup.infinitePart_prodEquiv_symm] using congrArg Subtype.val hi
  · simpa only [Subgroup.coe_mul, Prod.snd_mul, adelicUnitaryGroup.coe_maxCompactEquiv_symm,
      adelicUnitaryGroup.coe_finitePart, adelicUnipotent_snd, adelicLevi_snd,
      adelicUnitaryGroup.finitePart_prodEquiv_symm, hgf] using hf

end TauCeti.IsotropicSplitting
