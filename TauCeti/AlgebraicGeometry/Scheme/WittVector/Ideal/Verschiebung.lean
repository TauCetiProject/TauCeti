/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.WittVector.Ideal.Basic
public import TauCeti.AlgebraicGeometry.Scheme.WittVector.Verschiebung
import TauCeti.CategoryTheory.Sites.EpiMono
import TauCeti.RingTheory.WittVector.Ideal.Verschiebung

/-!
# The Verschiebung sequences of Witt ideal sheaves

Let `X` be a scheme, `p` a prime and `I` an ideal sheaf on `X`. The iterated Verschiebung
`V^k : WₙO_X → W_{n+k}O_X` carries the Witt ideal sheaf `WₙI` into `W_{n+k}I`, and
`V^k : WO_X → WO_X` carries `WI` into itself. This file proves that the sequences
`0 → WₙI → W_{n+k}I → W_kI → 0` and `0 → WI → WI → W_kI → 0` of sheaves of abelian groups,
formed by `V^k` and by the truncation to the first `k` Witt coordinates, are short exact.

For `k = 1` the first is the sequence `0 → WₙI → W_{n+1}I → W₁I → 0`, whose last term `W₁I` is the
ideal sheaf `I` through the zeroth Witt coordinate (`IdealSheafData.truncatedWittIdealSheafOneIso`
in `TauCeti.AlgebraicGeometry.Scheme.WittVector.Ideal.LengthOne`). For `n = 1` it is
`0 → W₁I → W_{1+k}I → W_kI → 0`, presenting `W_{1+k}I` as an extension of `W_kI` by `W₁I ≅ I`.
Through the long exact cohomology sequences, these sequences let properties of `I` pass by
induction on `n` to the Witt ideal sheaves `WₙI`: for instance, if the higher cohomology of `I`
vanishes, then so does that of every `WₙI`. Finiteness statements, such as finite length of the
cohomology over the Witt vectors of a perfect field, need in addition the module structures over
the Witt rings, under which `V` is semilinear only up to a Frobenius twist; this file records the
sequences as sheaves of abelian groups only. For the unit ideal sheaf, `WₙI = WₙO_X` and
`WI = WO_X` (`IdealSheafData.isIso_truncatedWittIdealSheafι_top`,
`IdealSheafData.isIso_wittIdealSheafι_top`), and up to these isomorphisms the sequences are
`0 → WₙO_X → W_{n+k}O_X → W_kO_X → 0` and `0 → WO_X → WO_X → W_kO_X → 0`.

The arguments are sectionwise and work over every open, not only over affine ones: over an open
`U`, the sections of `WₙI` are the Witt vectors of length `n` with coordinates in the kernel `J` of
`Γ(X, U) → Γ(V(I), ι⁻¹ U)`, and the ring-level inputs are that `V^k` maps `Wₙ(J)` into
`W_{n+k}(J)`, that the elements of `W_{n+k}(J)` whose first `k` coordinates vanish are the `V^k y`
with `y ∈ Wₙ(J)` (`TruncatedWittVector.mem_ideal_inf_ker_truncate_iff`, and
`WittVector.mem_ideal_inf_ker_truncate_iff` for full Witt vectors), and that truncation maps
`W_{n+k}(J)` onto `W_k(J)`.

## Main definitions

* `AlgebraicGeometry.Scheme.IdealSheafData.truncatedWittIdealSheafIterateVerschiebung`,
  `AlgebraicGeometry.Scheme.IdealSheafData.wittIdealSheafIterateVerschiebung`: the restrictions
  `V^k : WₙI → W_{n+k}I` and `V^k : WI → WI`, which commute with the truncations.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.shortExact_truncatedWittIdealSheafIterateVerschiebung`:
  the sequence `0 → WₙI → W_{n+k}I → W_kI → 0` is short exact.
* `AlgebraicGeometry.Scheme.IdealSheafData.shortExact_wittIdealSheafIterateVerschiebung`: the
  sequence `0 → WI → WI → W_kI → 0` is short exact.

## References

* P. Berthelot, S. Bloch and H. Esnault, *On Witt vector cohomology for singular varieties*,
  Compos. Math. 143 (2007), §2, opening paragraphs.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable (p : ℕ) [Fact p.Prime] {X : Scheme.{u}}

namespace IdealSheafData

variable (I : X.IdealSheafData)

/-! ### Verschiebung on Witt ideal sheaves -/

/-- The iterated Verschiebung `V^k : WₙI → W_{n+k}I` of Witt ideal sheaves: `V^k` carries Witt
vectors with coordinates in `I` to Witt vectors with coordinates in `I`. -/
noncomputable def truncatedWittIdealSheafIterateVerschiebung (n k : ℕ) :
    I.truncatedWittIdealSheaf p n ⟶ I.truncatedWittIdealSheaf p (n + k) :=
  (KernelFork.IsLimit.lift' (I.isLimitTruncatedWittIdealSheafKernelFork p (n + k))
    (I.truncatedWittIdealSheafι p n ≫ X.truncatedWittVectorSheafIterateVerschiebung p n k) <|
    (I.comp_truncatedWittVectorSheafRestrict_eq_zero_iff p (n + k) _).2 fun U _ ⟨x, hx⟩ ↦ by
      subst hx
      -- the Verschiebung of sheaves does not unfold, so its value on sections is rewritten by its
      -- `_hom_app_apply` lemma before the ring-level statement applies
      refine (I.mem_range_truncatedWittIdealSheafι_app_iff p (n + k) U _).2 <|
        (congrArg (· ∈ TruncatedWittVector.ideal p (n + k) (RingHom.ker (I.subschemeι.app U).hom))
          (X.truncatedWittVectorSheafIterateVerschiebung_hom_app_apply p n k U
            ((I.truncatedWittIdealSheafι p n).hom.app (op U) x))).mpr ?_
      exact (TruncatedWittVector.iterateVerschiebung_mem_ideal_iff k).2 <|
        (I.mem_range_truncatedWittIdealSheafι_app_iff p n U _).1 ⟨x, rfl⟩).val

@[reassoc (attr := simp)]
theorem truncatedWittIdealSheafIterateVerschiebung_truncatedWittIdealSheafι (n k : ℕ) :
    I.truncatedWittIdealSheafIterateVerschiebung p n k ≫ I.truncatedWittIdealSheafι p (n + k) =
      I.truncatedWittIdealSheafι p n ≫ X.truncatedWittVectorSheafIterateVerschiebung p n k :=
  (KernelFork.IsLimit.lift' _ _ _).property

/-- Over every open, `V^k : WₙI → W_{n+k}I` is the iterated Verschiebung of the underlying Witt
vectors. -/
@[simp]
theorem truncatedWittIdealSheafι_app_truncatedWittIdealSheafIterateVerschiebung_app (n k : ℕ)
    (U : X.Opens) (x : (I.truncatedWittIdealSheaf p n).obj.obj (op U)) :
    (I.truncatedWittIdealSheafι p (n + k)).hom.app (op U)
        ((I.truncatedWittIdealSheafIterateVerschiebung p n k).hom.app (op U) x) =
      TruncatedWittVector.iterateVerschiebung (p := p) (R := Γ(X, U)) n k
        ((I.truncatedWittIdealSheafι p n).hom.app (op U) x) :=
  congr(($(I.truncatedWittIdealSheafIterateVerschiebung_truncatedWittIdealSheafι p n k)).hom.app
    (op U) x).trans (X.truncatedWittVectorSheafIterateVerschiebung_hom_app_apply p n k U _)

/-- The iterated Verschiebung `V^k : WI → WI` of Witt ideal sheaves: `V^k` carries Witt vectors
with coordinates in `I` to Witt vectors with coordinates in `I`. -/
noncomputable def wittIdealSheafIterateVerschiebung (k : ℕ) :
    I.wittIdealSheaf p ⟶ I.wittIdealSheaf p :=
  (KernelFork.IsLimit.lift' (I.isLimitWittIdealSheafKernelFork p)
    (I.wittIdealSheafι p ≫ X.wittVectorSheafIterateVerschiebung p k) <|
    (I.comp_wittVectorSheafRestrict_eq_zero_iff p _).2 fun U _ ⟨x, hx⟩ ↦ by
      subst hx
      -- the Verschiebung of sheaves does not unfold, so its value on sections is rewritten by its
      -- `_hom_app_apply` lemma before the ring-level statement applies
      refine (I.mem_range_wittIdealSheafι_app_iff p U _).2 <|
        (congrArg (· ∈ WittVector.ideal p (RingHom.ker (I.subschemeι.app U).hom))
          (X.wittVectorSheafIterateVerschiebung_hom_app_apply p k U
            ((I.wittIdealSheafι p).hom.app (op U) x))).mpr ?_
      exact (WittVector.iterate_verschiebung_mem_ideal_iff k).2 <|
        (I.mem_range_wittIdealSheafι_app_iff p U _).1 ⟨x, rfl⟩).val

@[reassoc (attr := simp)]
theorem wittIdealSheafIterateVerschiebung_wittIdealSheafι (k : ℕ) :
    I.wittIdealSheafIterateVerschiebung p k ≫ I.wittIdealSheafι p =
      I.wittIdealSheafι p ≫ X.wittVectorSheafIterateVerschiebung p k :=
  (KernelFork.IsLimit.lift' _ _ _).property

/-- Over every open, `V^k : WI → WI` is the iterated Verschiebung of the underlying Witt
vectors. -/
@[simp]
theorem wittIdealSheafι_app_wittIdealSheafIterateVerschiebung_app (k : ℕ) (U : X.Opens)
    (x : (I.wittIdealSheaf p).obj.obj (op U)) :
    (I.wittIdealSheafι p).hom.app (op U)
        ((I.wittIdealSheafIterateVerschiebung p k).hom.app (op U) x) =
      (WittVector.verschiebung (p := p) (R := Γ(X, U)))^[k]
        ((I.wittIdealSheafι p).hom.app (op U) x) :=
  congr(($(I.wittIdealSheafIterateVerschiebung_wittIdealSheafι p k)).hom.app (op U) x).trans
    (X.wittVectorSheafIterateVerschiebung_hom_app_apply p k U _)

/-- The iterated Verschiebung `V^k : WₙI → W_{n+k}I` is a monomorphism. -/
instance (n k : ℕ) : Mono (I.truncatedWittIdealSheafIterateVerschiebung p n k) :=
  mono_of_mono_fac (I.truncatedWittIdealSheafIterateVerschiebung_truncatedWittIdealSheafι p n k)

/-- The iterated Verschiebung `V^k : WI → WI` is a monomorphism. -/
instance (k : ℕ) : Mono (I.wittIdealSheafIterateVerschiebung p k) :=
  mono_of_mono_fac (I.wittIdealSheafIterateVerschiebung_wittIdealSheafι p k)

/-- Truncating `V^k x ∈ W_{n+k}I` to its first `k` Witt coordinates gives zero. -/
@[reassoc (attr := simp)]
theorem truncatedWittIdealSheafIterateVerschiebung_truncatedWittIdealSheafTruncate (n k : ℕ) :
    I.truncatedWittIdealSheafIterateVerschiebung p n k ≫
        I.truncatedWittIdealSheafTruncate p (Nat.le_add_left k n) = 0 := by
  rw [← cancel_mono (I.truncatedWittIdealSheafι p k)]
  simp [Category.assoc]

/-- Truncating `V^k x ∈ WI` to its first `k` Witt coordinates gives zero. -/
@[reassoc (attr := simp)]
theorem wittIdealSheafIterateVerschiebung_wittIdealSheafTruncate (k : ℕ) :
    I.wittIdealSheafIterateVerschiebung p k ≫ I.wittIdealSheafTruncate p k = 0 := by
  rw [← cancel_mono (I.truncatedWittIdealSheafι p k)]
  simp [Category.assoc]

/-- `V^k : WₙI → W_{n+k}I` commutes with the truncations `W_{n+k}I → W_{m+k}I` and `WₙI → WₘI` to
the retained Witt coordinates. -/
@[reassoc (attr := simp)]
theorem truncatedWittIdealSheafIterateVerschiebung_truncatedWittIdealSheafTruncate_add {m n : ℕ}
    (k : ℕ) (h : m + k ≤ n + k) :
    I.truncatedWittIdealSheafIterateVerschiebung p n k ≫
        I.truncatedWittIdealSheafTruncate p h =
      I.truncatedWittIdealSheafTruncate p (Nat.le_of_add_le_add_right h) ≫
        I.truncatedWittIdealSheafIterateVerschiebung p m k := by
  rw [← cancel_mono (I.truncatedWittIdealSheafι p (m + k))]
  simp [Category.assoc]

/-- `V^k : WI → WI` followed by the truncation `WI → W_{n+k}I` is the truncation `WI → WₙI`
followed by `V^k : WₙI → W_{n+k}I`. -/
@[reassoc (attr := simp)]
theorem wittIdealSheafIterateVerschiebung_wittIdealSheafTruncate_add (n k : ℕ) :
    I.wittIdealSheafIterateVerschiebung p k ≫ I.wittIdealSheafTruncate p (n + k) =
      I.wittIdealSheafTruncate p n ≫ I.truncatedWittIdealSheafIterateVerschiebung p n k := by
  rw [← cancel_mono (I.truncatedWittIdealSheafι p (n + k))]
  simp [Category.assoc]

/-! ### The short exact sequences -/

/-- **The Verschiebung sequence of truncated Witt ideal sheaves.** For an ideal sheaf `I`, the
sequence `0 → WₙI → W_{n+k}I → W_kI → 0` of sheaves of abelian groups, formed by the iterated
Verschiebung `V^k` and the truncation to the first `k` Witt coordinates, is short exact. -/
theorem shortExact_truncatedWittIdealSheafIterateVerschiebung (n k : ℕ) :
    (ShortComplex.mk _ _
      (I.truncatedWittIdealSheafIterateVerschiebung_truncatedWittIdealSheafTruncate p n k)
      ).ShortExact where
  exact := TopCat.Sheaf.exact_of_isBasis X.isBasis_affineOpens
    fun U _ (s : (I.truncatedWittIdealSheaf p (n + k)).obj.obj (op U)) hs ↦ by
    -- `s` has coordinates in `I` and its first `k` coordinates vanish, so it is `V^k` of a Witt
    -- vector of length `n` with coordinates in `I`
    have hs' : (I.truncatedWittIdealSheafι p (n + k)).hom.app (op U) s ∈
        TruncatedWittVector.ideal p (n + k) (RingHom.ker (I.subschemeι.app U).hom) ⊓
          RingHom.ker (TruncatedWittVector.truncate (Nat.le_add_left k n)) :=
      ⟨(I.mem_range_truncatedWittIdealSheafι_app_iff p (n + k) U _).1 ⟨s, rfl⟩, by
        refine RingHom.mem_ker.2 <|
          (I.truncatedWittIdealSheafι_app_truncatedWittIdealSheafTruncate_app p _ U s).symm.trans ?_
        exact (congrArg _ hs).trans (map_zero _)⟩
    obtain ⟨y, hy, hys⟩ := TruncatedWittVector.mem_ideal_inf_ker_truncate_iff.1 hs'
    obtain ⟨t, rfl⟩ := (I.mem_range_truncatedWittIdealSheafι_app_iff p n U y).2 hy
    exact ⟨t, Sheaf.injective_app_of_mono (I.truncatedWittIdealSheafι p (n + k)) (op U)
      ((I.truncatedWittIdealSheafι_app_truncatedWittIdealSheafIterateVerschiebung_app p n k U
        t).trans hys)⟩

/-- **The Verschiebung sequence of Witt ideal sheaves.** For an ideal sheaf `I`, the sequence
`0 → WI → WI → W_kI → 0` of sheaves of abelian groups, formed by the iterated Verschiebung `V^k`
and the truncation to the first `k` Witt coordinates, is short exact. -/
theorem shortExact_wittIdealSheafIterateVerschiebung (k : ℕ) :
    (ShortComplex.mk _ _ (I.wittIdealSheafIterateVerschiebung_wittIdealSheafTruncate p k)
      ).ShortExact where
  exact := TopCat.Sheaf.exact_of_isBasis X.isBasis_affineOpens
    fun U _ (s : (I.wittIdealSheaf p).obj.obj (op U)) hs ↦ by
    -- `s` has coordinates in `I` and its first `k` coordinates vanish, so it is `V^k` of a Witt
    -- vector with coordinates in `I`
    have hs' : (I.wittIdealSheafι p).hom.app (op U) s ∈
        WittVector.ideal p (RingHom.ker (I.subschemeι.app U).hom) ⊓
          RingHom.ker (WittVector.truncate k) :=
      ⟨(I.mem_range_wittIdealSheafι_app_iff p U _).1 ⟨s, rfl⟩, by
        refine RingHom.mem_ker.2 ((I.truncatedWittIdealSheafι_app_wittIdealSheafTruncate_app
          p k U s).symm.trans ?_)
        exact (congrArg _ hs).trans (map_zero _)⟩
    obtain ⟨y, hy, hys⟩ := (WittVector.mem_ideal_inf_ker_truncate_iff k).1 hs'
    obtain ⟨t, rfl⟩ := (I.mem_range_wittIdealSheafι_app_iff p U y).2 hy
    exact ⟨t, Sheaf.injective_app_of_mono (I.wittIdealSheafι p) (op U)
      ((I.wittIdealSheafι_app_wittIdealSheafIterateVerschiebung_app p k U t).trans hys)⟩

end IdealSheafData

end AlgebraicGeometry.Scheme
