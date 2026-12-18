/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import TauCeti.Algebra.Lie.Orthogonal
import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# The reductivity criterion for forms closed under adjoints

Let `L` be a finite-dimensional Lie algebra over a field `F` and `B` a reflexive bilinear form on
`L` with anisotropic diagonal (over `ℝ`, an inner product). Suppose that the adjoint of every
`ad x` for `B` is again an inner derivation: for every `x` there is `x'` with
`B ⁅x', y⁆ z = B y ⁅x, z⁆` for all `y` and `z`. An invariant form satisfies this with `x' = -x`,
but the hypothesis is weaker. The form `⟪X, Y⟫ = tr(X Yᵀ)` on a Lie algebra of real matrices
closed under transposition satisfies it with `x' = xᵀ` and is not invariant.

Under these hypotheses `L` is reductive: the orthogonal complement of an ideal is a complementary
ideal (`LieSubmodule.isCompl_orthogonalOfAdjointClosed`), so every abelian ideal is central
(`LinearMap.BilinForm.le_center_of_isLieAbelian_of_adjointClosed`). The orthogonal complement of
the derived ideal is the centre, whence the orthogonal direct sum

`L = 𝔷(L) ⊕ ⁅L, L⁆`

(`LinearMap.BilinForm.isCompl_center_derivedSeries_one_of_adjointClosed`). The restriction of `B`
to `⁅L, L⁆` has the same properties, and the centre of `⁅L, L⁆` is zero, so `⁅L, L⁆` has no nonzero
abelian ideals: it has trivial radical, and in characteristic zero it is semisimple.

## Main results

* `LinearMap.BilinForm.orthogonalOfAdjointClosed_derivedSeries_one_eq_center`: for a reflexive
  right-separating form, the orthogonal complement of `⁅L, L⁆` is the centre.
* `LinearMap.BilinForm.isCompl_center_derivedSeries_one_of_adjointClosed`: `L = 𝔷(L) ⊕ ⁅L, L⁆`.
* `LinearMap.BilinForm.hasTrivialRadical_derivedSeries_one_of_adjointClosed`: `⁅L, L⁆` has
  trivial radical.
* `LinearMap.BilinForm.hasCentralRadical_of_adjointClosed`: `L` is reductive.
* `LinearMap.BilinForm.isSemisimple_derivedSeries_one_of_adjointClosed`: in characteristic zero,
  `⁅L, L⁆` is semisimple.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Chapter I, §8 (real Lie algebras of matrices closed under conjugate transpose
  are reductive) and Chapter VII, §2.
-/

public section

open LieAlgebra

namespace LinearMap.BilinForm

section CommRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] {B : LinearMap.BilinForm R L}
  (hAdj : ∀ x : L, ∃ x' : L, LinearMap.IsAdjointPair B B
    (LieModule.toEnd R L L x') (LieModule.toEnd R L L x))

/-- For a reflexive right-separating form for which the adjoint of every `ad x` is some `ad x'`,
the orthogonal complement of the derived ideal `⁅L, L⁆` is the centre. -/
theorem orthogonalOfAdjointClosed_derivedSeries_one_eq_center (hrefl : B.IsRefl)
    (hB : B.SeparatingRight) :
    (derivedSeries R L 1).orthogonalOfAdjointClosed B hAdj = center R L := by
  ext z
  rw [LieSubmodule.mem_orthogonalOfAdjointClosed, LieModule.mem_maxTrivSubmodule]
  constructor
  · -- `B w ⁅x, z⁆ = B ⁅x', w⁆ z` vanishes for every `w`, since `⁅x', w⁆ ∈ ⁅L, L⁆`.
    intro hz x
    obtain ⟨x', hx'⟩ := hAdj x
    refine hB _ fun w ↦ ?_
    rw [← LieModule.toEnd_apply_apply R L L x z, ← hx' w z, LieModule.toEnd_apply_apply]
    exact hz _ (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x') (LieSubmodule.mem_top w))
  · -- By reflexivity `B ⁅x, y⁆ z = 0` follows from `B z ⁅x, y⁆ = B ⁅x', z⁆ y = 0`.
    intro hz d hd
    have hker : (derivedSeries R L 1).toSubmodule ≤ LinearMap.ker (B.flip z) := by
      rw [← LieIdeal.toLieSubalgebra_toSubmodule, coe_derivedSeries_one_eq]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, y, rfl⟩
      obtain ⟨x', hx'⟩ := hAdj x
      refine hrefl _ _ ?_
      rw [← LieModule.toEnd_apply_apply R L L x y, ← hx' z y, LieModule.toEnd_apply_apply, hz x',
        LinearMap.map_zero₂]
    simpa only [LinearMap.mem_ker, LinearMap.BilinForm.flip_apply] using hker hd

end CommRing

section Field

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]

/-- The restriction of `B` to an ideal `J` spanning `L` together with the centre again has its
adjoints of inner derivations among the inner derivations: the component in `J` of `x'` has the
same adjoint action as `x'`. -/
private theorem exists_isAdjointPair_compl₁₂_incl {B : LinearMap.BilinForm F L}
    (hAdj : ∀ x : L, ∃ x' : L, LinearMap.IsAdjointPair B B
      (LieModule.toEnd F L L x') (LieModule.toEnd F L L x))
    (J : LieIdeal F L) (hJ : Codisjoint (center F L) J) (x : J) :
    ∃ x' : J, LinearMap.IsAdjointPair (B.compl₁₂ J.incl.toLinearMap J.incl.toLinearMap)
      (B.compl₁₂ J.incl.toLinearMap J.incl.toLinearMap)
      (LieModule.toEnd F J J x') (LieModule.toEnd F J J x) := by
  obtain ⟨x', hx'⟩ := hAdj x
  obtain ⟨c, hc, d, hd, rfl⟩ :=
    (LieSubmodule.mem_sup _ _ x').mp (hJ.eq_top ▸ LieSubmodule.mem_top x')
  refine ⟨⟨d, hd⟩, fun u v ↦ ?_⟩
  have hcu : ⁅c, (u : L)⁆ = 0 := by
    rw [← lie_skew, (LieModule.mem_maxTrivSubmodule F L L c).mp hc, neg_zero]
  have h := hx' u v
  simp only [LieModule.toEnd_apply_apply, add_lie, hcu, zero_add] at h
  simpa only [compl₁₂_apply, LieHom.coe_toLinearMap, LieIdeal.incl_apply,
    LieModule.toEnd_apply_apply, LieIdeal.coe_bracket_of_module, LieSubmodule.coe_bracket] using h

variable [FiniteDimensional F L]
  {B : LinearMap.BilinForm F L} (hrefl : B.IsRefl) (hani : B.toQuadraticMap.Anisotropic)
  (hAdj : ∀ x : L, ∃ x' : L, LinearMap.IsAdjointPair B B
    (LieModule.toEnd F L L x') (LieModule.toEnd F L L x))
include hrefl hani hAdj

/-- For a reflexive anisotropic form for which the adjoint of every `ad x` is some `ad x'`, every
abelian ideal is central. -/
theorem le_center_of_isLieAbelian_of_adjointClosed (I : LieIdeal F L) [IsLieAbelian I] :
    I ≤ center F L := by
  have hc := I.isCompl_orthogonalOfAdjointClosed hAdj hrefl hani
  intro x hx
  rw [LieModule.mem_maxTrivSubmodule]
  intro y
  -- Split `y = a + b` along `L = I ⊕ I^⊥`; `⁅a, x⁆ = 0` as `I` is abelian, and `⁅b, x⁆` lies in
  -- both ideals `I` and `I^⊥`.
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    (LieSubmodule.mem_sup _ _ y).mp (hc.codisjoint.eq_top ▸ LieSubmodule.mem_top y)
  have hbx : ⁅b, x⁆ ∈ I ⊓ I.orthogonalOfAdjointClosed B hAdj :=
    (LieSubmodule.mem_inf _ _ _).mpr ⟨I.lie_mem hx, lie_mem_left F L _ b x hb⟩
  rw [add_lie, LieIdeal.lie_eq_zero_of_mem ha hx, zero_add,
    ← LieSubmodule.mem_bot (R := F) (L := L), ← hc.disjoint.eq_bot]
  exact hbx

/-- **`L = 𝔷(L) ⊕ ⁅L, L⁆`** for a reflexive anisotropic form for which the adjoint of every `ad x`
is some `ad x'`. -/
theorem isCompl_center_derivedSeries_one_of_adjointClosed :
    IsCompl (center F L) (derivedSeries F L 1) := by
  have h := (derivedSeries F L 1).isCompl_orthogonalOfAdjointClosed hAdj hrefl hani
  rwa [orthogonalOfAdjointClosed_derivedSeries_one_eq_center hAdj hrefl
    (B.nondegenerate_of_anisotropic hani).2, isCompl_comm] at h

/-- For a reflexive anisotropic form for which the adjoint of every `ad x` is some `ad x'`, the
derived ideal `⁅L, L⁆` has trivial radical. -/
theorem hasTrivialRadical_derivedSeries_one_of_adjointClosed :
    HasTrivialRadical F (derivedSeries F L 1) := by
  set D := derivedSeries F L 1
  have hc := isCompl_center_derivedSeries_one_of_adjointClosed hrefl hani hAdj
  rw [hasTrivialRadical_iff_no_abelian_ideals]
  intro I _
  -- `B` restricted to `D` satisfies the same hypotheses, so `I` is central in `D`, and the
  -- centre of `D` is zero.
  have hle := le_center_of_isLieAbelian_of_adjointClosed (hrefl.compl₁₂ D.incl.toLinearMap)
    (B.anisotropic_toQuadraticMap_compl₁₂ hani D.incl.toLinearMap D.incl_injective)
    (exists_isAdjointPair_compl₁₂_incl hAdj D hc.codisjoint) I
  rwa [D.center_eq_bot_of_isCompl_center hc, le_bot_iff] at hle

/-- **The reductivity criterion**: a finite-dimensional Lie algebra with a reflexive anisotropic
form for which the adjoint of every `ad x` is some `ad x'` is reductive, its radical being its
centre. -/
theorem hasCentralRadical_of_adjointClosed : HasCentralRadical F L := by
  have := hasTrivialRadical_derivedSeries_one_of_adjointClosed hrefl hani hAdj
  exact TauCeti.hasCentralRadical_of_hasTrivialRadical_derivedSeries F L

/-- In characteristic zero, the derived ideal `⁅L, L⁆` of a finite-dimensional Lie algebra with a
reflexive anisotropic form for which the adjoint of every `ad x` is some `ad x'` is semisimple. -/
theorem isSemisimple_derivedSeries_one_of_adjointClosed [CharZero F] :
    IsSemisimple F (derivedSeries F L 1) := by
  have := hasTrivialRadical_derivedSeries_one_of_adjointClosed hrefl hani hAdj
  infer_instance

end Field

end LinearMap.BilinForm
