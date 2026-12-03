/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Single
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Basic

import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.SingleHomology
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Adjunction
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Projective
import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Balance

/-!
# Dimension shifting for Tor in the left module

`Tor` over an essentially small preadditive category `C` is defined by deriving the tensor product
in the left module, but by balance it is also computed by tensoring a projective resolution `Q` of
the right module `G` with the left module. Since tensoring with a projective right module is
exact, a short exact sequence `0 → F₁ → F₂ → F₃ → 0` of left modules gives a short exact sequence
of complexes `Q ⊗_C F₁ → Q ⊗_C F₂ → Q ⊗_C F₃`, and its connecting map identifies
`Tor_{n+2}(G, F₃)` with `Tor_{n+1}(G, F₁)` whenever `Tor_{n+1}(G, F₂)` and `Tor_{n+2}(G, F₂)`
vanish (`CategoryTheory.ShortComplex.ShortExact.isZero_tor_add_two_X₃_iff`).

Iterating along the syzygies of a complex `K` of left modules that is exact in positive degrees
and whose terms have vanishing positive-degree `Tor` (for instance a projective or a flat
resolution) compares `Tor` of the cokernel `K.opcycles 0` in degree `i + k + 1` with `Tor` of the
`k`-th syzygy `K.opcycles k` in degree `i + 1`
(`TauCeti.ModCat.isZero_tor_opcycles_zero_iff`). For a quasi-isomorphism `K ⟶ F[0]` this gives
`Tor_{n+1}(G, F) = 0 ↔ Tor₁(G, K.opcycles n) = 0`
(`TauCeti.ModCat.isZero_tor_succ_iff_isZero_tor_one_opcycles`), the step used to characterize flat
dimension by syzygies.

## References

* H. Cartan and S. Eilenberg, *Homological algebra*, Princeton University Press, 1956,
  Chapter VI, Theorem 1.5a, p. 109, for dimension shifting of `Tor` in the second variable along
  a projective presentation.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- Tensoring left modules with a fixed complex of right modules is additive, so it sends short
complexes of left modules to short complexes of complexes. -/
instance (K : ChainComplex (ModCat.{w} Cᵒᵖ) ℕ) :
    ((tensor.mapHomologicalComplex _).obj K).asFunctor.Additive where
  map_add {F F'} f g := by
    ext n : 1
    rw [add_f_apply]
    -- In degree `n` the map is that of tensoring with the fixed right module `K.X n`.
    exact (tensor.obj (K.X n)).map_add (f := f) (g := g)

/-- Tensoring a short exact sequence of left modules with a complex of projective right modules
gives a short exact sequence of complexes. -/
private theorem shortExact_map_tensorComplex {K : ChainComplex (ModCat.{w} Cᵒᵖ) ℕ}
    (hK : ∀ n, Projective (K.X n)) {S : ShortComplex (ModCat.{w} C)} (hS : S.ShortExact) :
    (S.map ((tensor.mapHomologicalComplex _).obj K).asFunctor).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  refine shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  let T := tensor.obj (K.X n)
  have := hK n
  -- In degree `n` the complex functor is the tensor with the projective right module `K.X n`.
  exact .mk' (hS.exact.map_of_epi_of_preservesCokernel T hS.epi_g inferInstance)
    (T.map_mono S.f) (T.map_epi S.g)

end TauCeti.ModCat

namespace CategoryTheory.ShortComplex.ShortExact

open TauCeti (ModCat)
open TauCeti.ModCat (tensor tor torObjIsoHomologyRight shortExact_map_tensorComplex)

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- Dimension shifting for `Tor` in the left module: in a short exact sequence
`0 → F₁ → F₂ → F₃ → 0` of left modules, if `Tor_{n+1}(G, F₂)` and `Tor_{n+2}(G, F₂)` vanish,
then `Tor_{n+2}(G, F₃)` vanishes exactly when `Tor_{n+1}(G, F₁)` does. -/
theorem isZero_tor_add_two_X₃_iff {S : ShortComplex (ModCat.{w} C)} (hS : S.ShortExact)
    (G : ModCat.{w} Cᵒᵖ) (n : ℕ) (h₁ : IsZero (((tor (n + 1)).obj G).obj S.X₂))
    (h₂ : IsZero (((tor (n + 2)).obj G).obj S.X₂)) :
    IsZero (((tor (n + 2)).obj G).obj S.X₃) ↔ IsZero (((tor (n + 1)).obj G).obj S.X₁) := by
  let Q := CategoryTheory.projectiveResolution G
  let e (m : ℕ) := torObjIsoHomologyRight Q m
  have hT := shortExact_map_tensorComplex Q.projective hS
  -- The connecting map `H_{n+2}(Q ⊗ F₃) ⟶ H_{n+1}(Q ⊗ F₁)` is an isomorphism. The homology of
  -- the image of `S` in degree `m` is by definition the value of the functor in `e m`.
  let δ := hT.δIso (n + 2) (n + 1) rfl (h₂.of_iso ((e (n + 2)).app S.X₂).symm)
    (h₁.of_iso ((e (n + 1)).app S.X₂).symm)
  exact ((e (n + 2)).app S.X₃ ≪≫ δ ≪≫ ((e (n + 1)).app S.X₁).symm).isZero_iff

end CategoryTheory.ShortComplex.ShortExact

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- Dimension shifting along the syzygies of a complex of left modules. Let `K` be exact in every
positive degree, with terms whose `Tor` against every right module vanishes in positive degrees.
Then `Tor_{i+k+1}(G, K.opcycles 0)` vanishes exactly when `Tor_{i+1}(G, K.opcycles k)` does. -/
theorem isZero_tor_opcycles_zero_iff (K : ChainComplex (ModCat.{w} C) ℕ)
    (hK : ∀ k, K.ExactAt (k + 1))
    (hX : ∀ (k m : ℕ) (G : ModCat.{w} Cᵒᵖ), IsZero (((tor (m + 1)).obj G).obj (K.X k)))
    (G : ModCat.{w} Cᵒᵖ) (i k : ℕ) :
    IsZero (((tor (i + k + 1)).obj G).obj (K.opcycles 0)) ↔
      IsZero (((tor (i + 1)).obj G).obj (K.opcycles k)) := by
  induction k generalizing i with
  -- `i + 0 + 1` is `i + 1` by definition of addition.
  | zero => exact Iff.rfl
  | succ k ih =>
    -- The syzygy sequence `0 → K.opcycles (k + 1) → K.X k → K.opcycles k → 0`.
    have hS := K.shortExact_mk_fromOpcycles_pOpcycles (k + 1) k rfl (hK k)
    rw [show i + (k + 1) + 1 = i + 1 + k + 1 by omega, ih (i + 1)]
    exact hS.isZero_tor_add_two_X₃_iff G i (hX k i G) (hX k (i + 1) G)

/-- For a quasi-isomorphism `π : K ⟶ F[0]` from a complex of left modules whose terms have
vanishing positive-degree `Tor`, `Tor_{n+1}(G, F)` vanishes exactly when `Tor₁` of `G` and the
`n`-th syzygy `K.opcycles n` vanishes. -/
theorem isZero_tor_succ_iff_isZero_tor_one_opcycles {K : ChainComplex (ModCat.{w} C) ℕ}
    {F : ModCat.{w} C} (π : K ⟶ (ChainComplex.single₀ _).obj F) [QuasiIso π]
    (hX : ∀ (k m : ℕ) (G : ModCat.{w} Cᵒᵖ), IsZero (((tor (m + 1)).obj G).obj (K.X k)))
    (G : ModCat.{w} Cᵒᵖ) (n : ℕ) :
    IsZero (((tor (n + 1)).obj G).obj F) ↔ IsZero (((tor 1).obj G).obj (K.opcycles n)) := by
  have hK (k : ℕ) : K.ExactAt (k + 1) :=
    (quasiIsoAt_iff_exactAt' π (k + 1) (ChainComplex.exactAt_succ_single_obj F k)).1 inferInstance
  -- The cokernel of the first differential of `K` is `F`.
  let e : K.opcycles 0 ≅ F :=
    K.isoHomologyι₀.symm ≪≫ isoOfQuasiIsoAt π 0 ≪≫ singleObjHomologySelfIso _ _ _
  rw [← (((tor (n + 1)).obj G).mapIso e).isZero_iff, ← isZero_tor_opcycles_zero_iff K hK hX G 0 n,
    Nat.zero_add]

end TauCeti.ModCat
