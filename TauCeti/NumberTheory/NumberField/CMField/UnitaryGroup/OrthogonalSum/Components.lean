/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Block

/-!
# The components of block-diagonal elements of adelic unitary groups

Let `E` be a CM field, `s` signs on `ι` and `s′` signs on `κ`. The block-diagonal embedding
`(g, g′) ↦ diag(g, g′)` of `G(s) × G(s′)` in `G(Sum.elim s s′)`
(`TauCeti.adelicUnitaryGroup.sumHom`) is the product of a block-diagonal embedding of the
archimedean groups and one of the finite adelic groups. This file defines these two embeddings.

## Main definitions and results

* `TauCeti.infiniteAdelicUnitaryGroup.sumHom E s s'`: the block-diagonal embedding
  `G_∞(s) × G_∞(s′) →* G_∞(Sum.elim s s′)`.
* `TauCeti.finiteAdelicUnitaryGroup.sumHom E ι κ`: the block-diagonal embedding
  `G_f(ι) × G_f(κ) →* G_f(ι ⊕ κ)`.
* `TauCeti.infiniteAdelicUnitaryGroup.sumHom_injective`,
  `TauCeti.finiteAdelicUnitaryGroup.sumHom_injective`: both are injective.
* `TauCeti.infiniteAdelicUnitaryGroup.continuous_sumHom`,
  `TauCeti.finiteAdelicUnitaryGroup.continuous_sumHom`: both are continuous.
* `TauCeti.adelicUnitaryGroup.infinitePart_sumHom`, `TauCeti.adelicUnitaryGroup.finitePart_sumHom`:
  they are the components of `TauCeti.adelicUnitaryGroup.sumHom`.
* `TauCeti.adelicUnitaryGroup.sumHom_ofInfinite`, `TauCeti.adelicUnitaryGroup.sumHom_ofFinite`:
  the block-diagonal image of real points is real, and that of finite points is finite.
* `TauCeti.adelicUnitaryGroup.sumHom_mul_eq_ofInfinite_mul_ofFinite`: translating by
  `diag(δ₁ u₁, δ₂ u₂)`, for real points `δ` and finite points `u`, is translating the real part by
  `diag(δ₁, δ₂)` and the finite part by `diag(u₁, u₂)`.

## Attribution

Adapted from the components of `New.G.blockEmb` used in
`src/Lib/Adelic/AutomorphicForms/BlockPeriods.lean` (`New.Seesaw.val_fst_blockEmb_one`,
`New.Seesaw.fst_blockEmb_one_one`) of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6` (Apache 2.0),
which descends from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026
Anthropic, PBC). There the second block has rank one and all signs are `1`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The block-diagonal embedding `G_∞(s) × G_∞(s′) →* G_∞(Sum.elim s s′)`,
`(z, z′) ↦ diag(z, z′)`, of the archimedean unitary groups. -/
def infiniteAdelicUnitaryGroup.sumHom (s : ι → ℤˣ) (s' : κ → ℤˣ) :
    infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s' →*
      infiniteAdelicUnitaryGroup E (Sum.elim s s') :=
  ((adelicUnitaryGroup.infinitePart E _).comp (adelicUnitaryGroup.sumHom E s s')).comp
    ((adelicUnitaryGroup.ofInfinite E s).prodMap (adelicUnitaryGroup.ofInfinite E s'))

variable (ι κ) in
/-- The block-diagonal embedding `G_f(ι) × G_f(κ) →* G_f(ι ⊕ κ)`, `(g, g′) ↦ diag(g, g′)`, of the
finite adelic unitary groups. -/
def finiteAdelicUnitaryGroup.sumHom :
    finiteAdelicUnitaryGroup E ι × finiteAdelicUnitaryGroup E κ →*
      finiteAdelicUnitaryGroup E (ι ⊕ κ) :=
  ((adelicUnitaryGroup.finitePart E _).comp
    (adelicUnitaryGroup.sumHom E (1 : ι → ℤˣ) (1 : κ → ℤˣ))).comp
    ((adelicUnitaryGroup.ofFinite E 1).prodMap (adelicUnitaryGroup.ofFinite E 1))

variable {E} {s : ι → ℤˣ} {s' : κ → ℤˣ}

/-- The matrix of `diag(z, z′)` is block-diagonal. -/
@[simp]
theorem infiniteAdelicUnitaryGroup.coe_sumHom
    (z : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s') :
    (infiniteAdelicUnitaryGroup.sumHom E s s' z : GL (ι ⊕ κ) (InfiniteAdeleRing E)) =
      fromBlocksGL ((z.1 : GL ι (InfiniteAdeleRing E)), (z.2 : GL κ (InfiniteAdeleRing E))) := by
  simp [infiniteAdelicUnitaryGroup.sumHom]

/-- The matrix of `diag(g, g′)` is block-diagonal. -/
@[simp]
theorem finiteAdelicUnitaryGroup.coe_sumHom
    (g : finiteAdelicUnitaryGroup E ι × finiteAdelicUnitaryGroup E κ) :
    (finiteAdelicUnitaryGroup.sumHom E ι κ g : GL (ι ⊕ κ) 𝔸ᶠ[E]) =
      fromBlocksGL ((g.1 : GL ι 𝔸ᶠ[E]), (g.2 : GL κ 𝔸ᶠ[E])) := by
  simp [finiteAdelicUnitaryGroup.sumHom]

/-- The block-diagonal embedding of the archimedean unitary groups is injective. -/
theorem infiniteAdelicUnitaryGroup.sumHom_injective :
    Function.Injective (infiniteAdelicUnitaryGroup.sumHom E s s') := fun g h hgh ↦ by
  have hgh' := fromBlocksGL_injective <| by simpa only [coe_sumHom] using congrArg Subtype.val hgh
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hgh')) (Subtype.ext (congrArg Prod.snd hgh'))

/-- The block-diagonal embedding of the finite adelic unitary groups is injective. -/
theorem finiteAdelicUnitaryGroup.sumHom_injective :
    Function.Injective (finiteAdelicUnitaryGroup.sumHom E ι κ) := fun g h hgh ↦ by
  have hgh' := fromBlocksGL_injective <| by simpa only [coe_sumHom] using congrArg Subtype.val hgh
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hgh')) (Subtype.ext (congrArg Prod.snd hgh'))

/-- The block-diagonal embedding of the archimedean unitary groups is continuous. -/
@[fun_prop]
theorem infiniteAdelicUnitaryGroup.continuous_sumHom :
    Continuous (infiniteAdelicUnitaryGroup.sumHom E s s') :=
  continuous_induced_rng.2 <| (continuous_fromBlocksGL.comp
    (continuous_subtypeVal.prodMap continuous_subtypeVal)).congr fun z ↦
      (infiniteAdelicUnitaryGroup.coe_sumHom z).symm

/-- The block-diagonal embedding of the finite adelic unitary groups is continuous. -/
@[fun_prop]
theorem finiteAdelicUnitaryGroup.continuous_sumHom :
    Continuous (finiteAdelicUnitaryGroup.sumHom E ι κ) :=
  continuous_induced_rng.2 <| (continuous_fromBlocksGL.comp
    (continuous_subtypeVal.prodMap continuous_subtypeVal)).congr fun g ↦
      (finiteAdelicUnitaryGroup.coe_sumHom g).symm

namespace adelicUnitaryGroup

/-- The archimedean component of `diag(g, g′)` is `diag(g_∞, g′_∞)`. -/
@[simp]
theorem infinitePart_sumHom (g : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    infinitePart E _ (sumHom E s s' g) =
      infiniteAdelicUnitaryGroup.sumHom E s s' (infinitePart E s g.1, infinitePart E s' g.2) :=
  Subtype.ext (by simp)

/-- The finite component of `diag(g, g′)` is `diag(g_f, g′_f)`. -/
@[simp]
theorem finitePart_sumHom (g : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    finitePart E _ (sumHom E s s' g) =
      finiteAdelicUnitaryGroup.sumHom E ι κ (finitePart E s g.1, finitePart E s' g.2) :=
  Subtype.ext (by simp)

end adelicUnitaryGroup

end TauCeti

section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing NNReal

namespace TauCeti

namespace adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι κ : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {s : ι → ℤˣ} {s' : κ → ℤˣ}

/-- **Splitting a block diagonal translate.** For real points `δ` and finite points `u` of the two
blocks, translating `g` by `diag(δ₁ u₁, δ₂ u₂)` is translating its real part by `diag(δ₁, δ₂)` and
its finite part by `diag(u₁, u₂)`. -/
theorem sumHom_mul_eq_ofInfinite_mul_ofFinite
    (δ : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s')
    (u : finiteAdelicUnitaryGroup E ι × finiteAdelicUnitaryGroup E κ)
    (g : adelicUnitaryGroup E (Sum.elim s s')) :
    sumHom E s s' (ofInfinite E s δ.1 * ofFinite E s u.1, ofInfinite E s' δ.2 * ofFinite E s' u.2) *
        g =
      ofInfinite E _ (infiniteAdelicUnitaryGroup.sumHom E s s' δ * infinitePart E _ g) *
        ofFinite E _ (finiteAdelicUnitaryGroup.sumHom E ι κ u * finitePart E _ g) := by
  refine Subtype.ext (Prod.ext ?_ ?_) <;>
    simp [coe_sumHom, coe_ofInfinite, coe_ofFinite, coe_infinitePart, coe_finitePart,
      infiniteAdelicUnitaryGroup.coe_sumHom, finiteAdelicUnitaryGroup.coe_sumHom]

/-- The block-diagonal embedding sends two real points to the corresponding real point of the
orthogonal sum. -/
@[simp]
theorem sumHom_ofInfinite (z : infiniteAdelicUnitaryGroup E s)
    (w : infiniteAdelicUnitaryGroup E s') :
    sumHom E s s' (ofInfinite E s z, ofInfinite E s' w) =
      ofInfinite E _ (infiniteAdelicUnitaryGroup.sumHom E s s' (z, w)) := by
  have hone : finiteAdelicUnitaryGroup.sumHom E ι κ (1, 1) = 1 :=
    map_one (finiteAdelicUnitaryGroup.sumHom E ι κ)
  simpa [hone] using sumHom_mul_eq_ofInfinite_mul_ofFinite (s := s) (s' := s') (z, w) (1, 1) 1

/-- The block-diagonal embedding sends two finite adelic points to the corresponding finite
adelic point of the orthogonal sum. -/
@[simp]
theorem sumHom_ofFinite (u : finiteAdelicUnitaryGroup E ι) (v : finiteAdelicUnitaryGroup E κ) :
    sumHom E s s' (ofFinite E s u, ofFinite E s' v) =
      ofFinite E _ (finiteAdelicUnitaryGroup.sumHom E ι κ (u, v)) := by
  have hone : infiniteAdelicUnitaryGroup.sumHom E s s' (1, 1) = 1 :=
    map_one (infiniteAdelicUnitaryGroup.sumHom E s s')
  simpa [hone] using sumHom_mul_eq_ofInfinite_mul_ofFinite (s := s) (s' := s') (1, 1) (u, v) 1

end adelicUnitaryGroup

end TauCeti

end
