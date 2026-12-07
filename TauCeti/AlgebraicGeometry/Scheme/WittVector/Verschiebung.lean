/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.WittVector.Ideal
public import TauCeti.CategoryTheory.Sites.EpiMono

/-!
# The Verschiebung sequences of Witt ideal sheaves

Let `X` be a scheme, `p` a prime and `I` an ideal sheaf on `X`. The Verschiebung `V`, which shifts
the Witt coordinates of a Witt vector one place to the right, is additive but not multiplicative,
so on the sheaves `WₙO_X` and `WO_X` of Witt vectors it is a map of sheaves of abelian groups. Its
`k`-th iterate `V^k : WₙO_X → W_{n+k}O_X` carries the Witt ideal sheaf `WₙI` into `W_{n+k}I`, and
`V^k : WO_X → WO_X` carries `WI` into itself. This file proves that the sequences
`0 → WₙI → W_{n+k}I → W_kI → 0` and `0 → WI → WI → W_kI → 0` of sheaves of abelian groups,
formed by `V^k` and by the truncation to the first `k` Witt coordinates, are short exact.

For `k = 1` the first is the sequence `0 → WₙI → W_{n+1}I → W₁I → 0`, whose last term `W₁I` has the
sections of `I` over an affine open as its sections (through the zeroth Witt coordinate,
`IdealSheafData.mem_range_truncatedWittIdealSheafι_app_iff_forall_coeff_mem`). For `n = 1` it is
`0 → W₁I → W_{1+k}I → W_kI → 0`, presenting `W_{1+k}I` as an extension of `W_kI` by a copy of
`I`. These sequences are how properties of the coherent sheaf `I`, such as the vanishing or
finiteness of its cohomology, pass by induction on `n` to the Witt ideal sheaves `WₙI`. For the
unit ideal sheaf, `WₙI = WₙO_X` and `WI = WO_X`
(`IdealSheafData.isIso_truncatedWittIdealSheafι_top`, `IdealSheafData.isIso_wittIdealSheafι_top`),
and up to these isomorphisms the sequences are `0 → WₙO_X → W_{n+k}O_X → W_kO_X → 0` and
`0 → WO_X → WO_X → W_kO_X → 0`.

The arguments are sectionwise and work over every open, not only over affine ones: over an open
`U`, the sections of `WₙI` are the Witt vectors of length `n` with coordinates in the kernel `J` of
`Γ(X, U) → Γ(V(I), ι⁻¹ U)`, and the ring-level inputs are that `V^k` maps `Wₙ(J)` into
`W_{n+k}(J)`, that the elements of `W_{n+k}(J)` whose first `k` coordinates vanish are the `V^k y`
with `y ∈ Wₙ(J)` (`TruncatedWittVector.mem_ideal_inf_ker_truncate_iff`, and
`WittVector.mem_ideal_inf_ker_truncate_iff` for full Witt vectors), and that truncation maps
`W_{n+k}(J)` onto `W_k(J)`.

## Main definitions

* `AlgebraicGeometry.Scheme.truncatedWittVectorSheafIterateVerschiebung`,
  `AlgebraicGeometry.Scheme.wittVectorSheafIterateVerschiebung`: the iterated Verschiebungs
  `V^k : WₙO_X → W_{n+k}O_X` and `V^k : WO_X → WO_X`.
* `AlgebraicGeometry.Scheme.IdealSheafData.truncatedWittIdealSheafIterateVerschiebung`,
  `AlgebraicGeometry.Scheme.IdealSheafData.wittIdealSheafIterateVerschiebung`: the restrictions
  `V^k : WₙI → W_{n+k}I` and `V^k : WI → WI`.
* `AlgebraicGeometry.Scheme.IdealSheafData.truncatedWittIdealSheafTruncate`,
  `AlgebraicGeometry.Scheme.IdealSheafData.wittIdealSheafTruncate`: the truncations `WₘI → WₙI`
  and `WI → WₙI`.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.shortExact_truncatedWittIdealSheafIterateVerschiebung`:
  the sequence `0 → WₙI → W_{n+k}I → W_kI → 0` is short exact.
* `AlgebraicGeometry.Scheme.IdealSheafData.shortExact_wittIdealSheafIterateVerschiebung`: the
  sequence `0 → WI → WI → W_kI → 0` is short exact.
* `AlgebraicGeometry.Scheme.IdealSheafData.truncatedWittIdealSheafTruncate_hom_app_surjective`,
  `AlgebraicGeometry.Scheme.IdealSheafData.wittIdealSheafTruncate_hom_app_surjective`: the
  truncations `WₘI → WₙI` and `WI → WₙI` are surjective on the sections over every open, so the
  tower `(WₙI)ₙ` has surjective transition maps on every open, the input of the criterion for the
  vanishing of the higher derived limits of a tower of sheaves.

## References

* P. Berthelot, S. Bloch and H. Esnault, *On Witt vector cohomology for singular varieties*,
  Compos. Math. 143 (2007), §2, opening paragraphs.
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable (p : ℕ) [Fact p.Prime] (X : Scheme.{u})

/-! ### Verschiebung and truncation on `WₙO_X` and `WO_X` -/

/-- The iterated Verschiebung `V^k : WₙO_X → W_{n+k}O_X`, a map of sheaves of abelian groups. On
sections it shifts the Witt coordinates `k` places to the right, inserting zeros. -/
noncomputable def truncatedWittVectorSheafIterateVerschiebung (n k : ℕ) :
    X.truncatedWittVectorAddCommGrpSheaf p n ⟶ X.truncatedWittVectorAddCommGrpSheaf p (n + k) :=
  ObjectProperty.homMk
    { app U := AddCommGrpCat.ofHom (TruncatedWittVector.iterateVerschiebung n k)
      naturality U V i := by
        ext x
        exact (TruncatedWittVector.map_iterateVerschiebung n k _ x).symm }

/-- On sections over `U`, `V^k : WₙO_X → W_{n+k}O_X` is the iterated Verschiebung of
`Wₙ(Γ(X, U))`. -/
@[simp]
theorem truncatedWittVectorSheafIterateVerschiebung_hom_app_apply (n k : ℕ) (U : X.Opens)
    (x : TruncatedWittVector p n Γ(X, U)) :
    (X.truncatedWittVectorSheafIterateVerschiebung p n k).hom.app (op U) x =
      TruncatedWittVector.iterateVerschiebung n k x :=
  (rfl)

/-- The iterated Verschiebung `V^k : WO_X → WO_X`, an endomorphism of sheaves of abelian groups.
On sections it shifts the Witt coordinates `k` places to the right, inserting zeros. -/
noncomputable def wittVectorSheafIterateVerschiebung (k : ℕ) :
    X.wittVectorAddCommGrpSheaf p ⟶ X.wittVectorAddCommGrpSheaf p :=
  ObjectProperty.homMk
    { app U := AddCommGrpCat.ofHom
        { toFun := (WittVector.verschiebung (p := p) (R := Γ(X, U.unop)))^[k]
          map_zero' := iterate_map_zero _ k
          map_add' := iterate_map_add _ k }
      naturality U V i := by
        ext x
        exact ((Function.Semiconj.iterate_right (fun y ↦ WittVector.map_verschiebung _ y)
          k) x).symm }

/-- On sections over `U`, `V^k : WO_X → WO_X` is the iterated Verschiebung of `W(Γ(X, U))`. -/
@[simp]
theorem wittVectorSheafIterateVerschiebung_hom_app_apply (k : ℕ) (U : X.Opens)
    (x : WittVector p Γ(X, U)) :
    (X.wittVectorSheafIterateVerschiebung p k).hom.app (op U) x =
      WittVector.verschiebung^[k] x :=
  (rfl)

/-- The iterated Verschiebung `V^k : WₙO_X → W_{n+k}O_X` is a monomorphism. -/
instance (n k : ℕ) : Mono (X.truncatedWittVectorSheafIterateVerschiebung p n k) :=
  Sheaf.mono_of_injective _ fun _ ↦ TruncatedWittVector.iterateVerschiebung_injective n k

/-- The iterated Verschiebung `V^k : WO_X → WO_X` is a monomorphism. -/
instance (k : ℕ) : Mono (X.wittVectorSheafIterateVerschiebung p k) :=
  Sheaf.mono_of_injective _ fun _ ↦ (WittVector.verschiebung_injective p _).iterate k

/-- Truncating `V^k x ∈ W_{n+k}O_X` to its first `k` Witt coordinates gives zero. -/
@[reassoc (attr := simp)]
theorem truncatedWittVectorSheafIterateVerschiebung_truncatedWittVectorAddCommGrpSheafTruncate
    (n k : ℕ) :
    X.truncatedWittVectorSheafIterateVerschiebung p n k ≫
        X.truncatedWittVectorAddCommGrpSheafTruncate p (Nat.le_add_left k n) = 0 := by
  ext ⟨U⟩ x
  have hx : TruncatedWittVector.iterateVerschiebung n k x ∈
      RingHom.ker (TruncatedWittVector.truncate (p := p) (R := Γ(X, U)) (Nat.le_add_left k n)) := by
    rw [← SetLike.mem_coe, TruncatedWittVector.ker_truncate_eq_range_iterateVerschiebung]
    exact ⟨x, rfl⟩
  exact (X.truncatedWittVectorAddCommGrpSheafTruncate_hom_app_apply p _ U _).trans hx

/-- Truncating `V^k x ∈ WO_X` to its first `k` Witt coordinates gives zero. -/
@[reassoc (attr := simp)]
theorem wittVectorSheafIterateVerschiebung_wittVectorAddCommGrpSheafTruncate (k : ℕ) :
    X.wittVectorSheafIterateVerschiebung p k ≫ X.wittVectorAddCommGrpSheafTruncate p k = 0 := by
  ext ⟨U⟩ x
  have hx : (WittVector.verschiebung (p := p) (R := Γ(X, U)))^[k] x ∈
      RingHom.ker (WittVector.truncate k) :=
    (WittVector.mem_ker_truncate _ _).2 fun _ hi ↦
      WittVector.iterate_verschiebung_coeff_eq_zero _ hi
  exact (X.wittVectorAddCommGrpSheafTruncate_hom_app_apply p k U _).trans hx

namespace IdealSheafData

variable {X} (I : X.IdealSheafData)

/-! ### Verschiebung and truncation on Witt ideal sheaves -/

/-- The iterated Verschiebung `V^k : WₙI → W_{n+k}I` of Witt ideal sheaves: `V^k` carries Witt
vectors with coordinates in `I` to Witt vectors with coordinates in `I`. -/
noncomputable def truncatedWittIdealSheafIterateVerschiebung (n k : ℕ) :
    I.truncatedWittIdealSheaf p n ⟶ I.truncatedWittIdealSheaf p (n + k) :=
  (KernelFork.IsLimit.lift' (I.isLimitTruncatedWittIdealSheafKernelFork p (n + k))
    (I.truncatedWittIdealSheafι p n ≫ X.truncatedWittVectorSheafIterateVerschiebung p n k) <|
    (I.comp_truncatedWittVectorSheafRestrict_eq_zero_iff p (n + k) _).2 fun U _ ⟨x, hx⟩ ↦ by
      subst hx
      exact (I.mem_range_truncatedWittIdealSheafι_app_iff p (n + k) U _).2 <|
        (TruncatedWittVector.iterateVerschiebung_mem_ideal_iff k).2 <|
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
    (op U) x)

/-- The truncation `WₘI → WₙI` of Witt ideal sheaves for `n ≤ m`: truncating keeps the Witt
coordinates in `I`. -/
noncomputable def truncatedWittIdealSheafTruncate {m n : ℕ} (h : n ≤ m) :
    I.truncatedWittIdealSheaf p m ⟶ I.truncatedWittIdealSheaf p n :=
  (KernelFork.IsLimit.lift' (I.isLimitTruncatedWittIdealSheafKernelFork p n)
    (I.truncatedWittIdealSheafι p m ≫ X.truncatedWittVectorAddCommGrpSheafTruncate p h) <|
    (I.comp_truncatedWittVectorSheafRestrict_eq_zero_iff p n _).2 fun U _ ⟨x, hx⟩ ↦ by
      subst hx
      -- the truncation of sheaves does not unfold, so its value on sections is rewritten by its
      -- `_hom_app_apply` lemma before the ring-level statement applies
      refine (I.mem_range_truncatedWittIdealSheafι_app_iff p n U _).2 <|
        (congrArg (· ∈ TruncatedWittVector.ideal p n (RingHom.ker (I.subschemeι.app U).hom))
          (X.truncatedWittVectorAddCommGrpSheafTruncate_hom_app_apply p h U
            ((I.truncatedWittIdealSheafι p m).hom.app (op U) x))).mpr ?_
      exact (TruncatedWittVector.map_truncate_ideal h _).le <| Ideal.mem_map_of_mem _ <|
        (I.mem_range_truncatedWittIdealSheafι_app_iff p m U _).1 ⟨x, rfl⟩).val

@[reassoc (attr := simp)]
theorem truncatedWittIdealSheafTruncate_truncatedWittIdealSheafι {m n : ℕ} (h : n ≤ m) :
    I.truncatedWittIdealSheafTruncate p h ≫ I.truncatedWittIdealSheafι p n =
      I.truncatedWittIdealSheafι p m ≫ X.truncatedWittVectorAddCommGrpSheafTruncate p h :=
  (KernelFork.IsLimit.lift' _ _ _).property

/-- Over every open, the truncation `WₘI → WₙI` is the truncation of the underlying Witt
vectors. -/
@[simp]
theorem truncatedWittIdealSheafι_app_truncatedWittIdealSheafTruncate_app {m n : ℕ} (h : n ≤ m)
    (U : X.Opens) (x : (I.truncatedWittIdealSheaf p m).obj.obj (op U)) :
    (I.truncatedWittIdealSheafι p n).hom.app (op U)
        ((I.truncatedWittIdealSheafTruncate p h).hom.app (op U) x) =
      TruncatedWittVector.truncate (p := p) (R := Γ(X, U)) h
        ((I.truncatedWittIdealSheafι p m).hom.app (op U) x) :=
  congr(($(I.truncatedWittIdealSheafTruncate_truncatedWittIdealSheafι p h)).hom.app (op U) x).trans
    (X.truncatedWittVectorAddCommGrpSheafTruncate_hom_app_apply p h U _)

/-- The iterated Verschiebung `V^k : WI → WI` of Witt ideal sheaves: `V^k` carries Witt vectors
with coordinates in `I` to Witt vectors with coordinates in `I`. -/
noncomputable def wittIdealSheafIterateVerschiebung (k : ℕ) :
    I.wittIdealSheaf p ⟶ I.wittIdealSheaf p :=
  (KernelFork.IsLimit.lift' (I.isLimitWittIdealSheafKernelFork p)
    (I.wittIdealSheafι p ≫ X.wittVectorSheafIterateVerschiebung p k) <|
    (I.comp_wittVectorSheafRestrict_eq_zero_iff p _).2 fun U _ ⟨x, hx⟩ ↦ by
      subst hx
      exact (I.mem_range_wittIdealSheafι_app_iff p U _).2 <|
        (WittVector.iterate_verschiebung_mem_ideal_iff k).2 <|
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
  congr(($(I.wittIdealSheafIterateVerschiebung_wittIdealSheafι p k)).hom.app (op U) x)

/-- The truncation `WI → WₙI` of Witt ideal sheaves: truncating keeps the Witt coordinates
in `I`. -/
noncomputable def wittIdealSheafTruncate (n : ℕ) :
    I.wittIdealSheaf p ⟶ I.truncatedWittIdealSheaf p n :=
  (KernelFork.IsLimit.lift' (I.isLimitTruncatedWittIdealSheafKernelFork p n)
    (I.wittIdealSheafι p ≫ X.wittVectorAddCommGrpSheafTruncate p n) <|
    (I.comp_truncatedWittVectorSheafRestrict_eq_zero_iff p n _).2 fun U _ ⟨x, hx⟩ ↦ by
      subst hx
      -- the truncation of sheaves does not unfold, so its value on sections is rewritten by its
      -- `_hom_app_apply` lemma before the ring-level statement applies
      refine (I.mem_range_truncatedWittIdealSheafι_app_iff p n U _).2 <|
        (congrArg (· ∈ TruncatedWittVector.ideal p n (RingHom.ker (I.subschemeι.app U).hom))
          (X.wittVectorAddCommGrpSheafTruncate_hom_app_apply p n U
            ((I.wittIdealSheafι p).hom.app (op U) x))).mpr ?_
      exact (TruncatedWittVector.map_wittVector_truncate_ideal n _).le <| Ideal.mem_map_of_mem _ <|
        (I.mem_range_wittIdealSheafι_app_iff p U _).1 ⟨x, rfl⟩).val

@[reassoc (attr := simp)]
theorem wittIdealSheafTruncate_truncatedWittIdealSheafι (n : ℕ) :
    I.wittIdealSheafTruncate p n ≫ I.truncatedWittIdealSheafι p n =
      I.wittIdealSheafι p ≫ X.wittVectorAddCommGrpSheafTruncate p n :=
  (KernelFork.IsLimit.lift' _ _ _).property

/-- Over every open, the truncation `WI → WₙI` is the truncation of the underlying Witt
vectors. -/
@[simp]
theorem truncatedWittIdealSheafι_app_wittIdealSheafTruncate_app (n : ℕ) (U : X.Opens)
    (x : (I.wittIdealSheaf p).obj.obj (op U)) :
    (I.truncatedWittIdealSheafι p n).hom.app (op U)
        ((I.wittIdealSheafTruncate p n).hom.app (op U) x) =
      WittVector.truncate (p := p) (R := Γ(X, U)) n ((I.wittIdealSheafι p).hom.app (op U) x) :=
  congr(($(I.wittIdealSheafTruncate_truncatedWittIdealSheafι p n)).hom.app (op U) x).trans
    (X.wittVectorAddCommGrpSheafTruncate_hom_app_apply p n U _)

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
  rw [← cancel_mono (I.truncatedWittIdealSheafι p k), Category.assoc,
    truncatedWittIdealSheafTruncate_truncatedWittIdealSheafι,
    truncatedWittIdealSheafIterateVerschiebung_truncatedWittIdealSheafι_assoc,
    truncatedWittVectorSheafIterateVerschiebung_truncatedWittVectorAddCommGrpSheafTruncate,
    comp_zero, zero_comp]

/-- Truncating `V^k x ∈ WI` to its first `k` Witt coordinates gives zero. -/
@[reassoc (attr := simp)]
theorem wittIdealSheafIterateVerschiebung_wittIdealSheafTruncate (k : ℕ) :
    I.wittIdealSheafIterateVerschiebung p k ≫ I.wittIdealSheafTruncate p k = 0 := by
  rw [← cancel_mono (I.truncatedWittIdealSheafι p k), Category.assoc,
    wittIdealSheafTruncate_truncatedWittIdealSheafι,
    wittIdealSheafIterateVerschiebung_wittIdealSheafι_assoc,
    wittVectorSheafIterateVerschiebung_wittVectorAddCommGrpSheafTruncate, comp_zero, zero_comp]

/-! ### Surjectivity of the truncations -/

/-- Over every open, the truncation `WₘI → WₙI` of Witt ideal sheaves is surjective on sections:
a Witt vector of length `n` with coordinates in `I` extends by zeros. -/
theorem truncatedWittIdealSheafTruncate_hom_app_surjective {m n : ℕ} (h : n ≤ m) (U : X.Opens) :
    Function.Surjective ((I.truncatedWittIdealSheafTruncate p h).hom.app (op U)) := by
  intro y
  have hy := (TruncatedWittVector.map_truncate_ideal h _).ge
    ((I.mem_range_truncatedWittIdealSheafι_app_iff p n U _).1 ⟨y, rfl⟩)
  obtain ⟨z, hz, hzy⟩ :=
    (Ideal.mem_map_iff_of_surjective _ (TruncatedWittVector.truncate_surjective h)).1 hy
  obtain ⟨x, rfl⟩ := (I.mem_range_truncatedWittIdealSheafι_app_iff p m U z).2 hz
  exact ⟨x, Sheaf.injective_app_of_mono (I.truncatedWittIdealSheafι p n) (op U)
    ((I.truncatedWittIdealSheafι_app_truncatedWittIdealSheafTruncate_app p h U x).trans hzy)⟩

/-- Over every open, the truncation `WI → WₙI` of Witt ideal sheaves is surjective on sections:
a Witt vector of length `n` with coordinates in `I` extends by zeros. -/
theorem wittIdealSheafTruncate_hom_app_surjective (n : ℕ) (U : X.Opens) :
    Function.Surjective ((I.wittIdealSheafTruncate p n).hom.app (op U)) := by
  intro y
  have hy := (TruncatedWittVector.map_wittVector_truncate_ideal n _).ge
    ((I.mem_range_truncatedWittIdealSheafι_app_iff p n U _).1 ⟨y, rfl⟩)
  obtain ⟨z, hz, hzy⟩ :=
    (Ideal.mem_map_iff_of_surjective _ (WittVector.truncate_surjective p n _)).1 hy
  obtain ⟨x, rfl⟩ := (I.mem_range_wittIdealSheafι_app_iff p U z).2 hz
  exact ⟨x, Sheaf.injective_app_of_mono (I.truncatedWittIdealSheafι p n) (op U)
    ((I.truncatedWittIdealSheafι_app_wittIdealSheafTruncate_app p n U x).trans hzy)⟩

/-- The truncation `WₘI → WₙI` of Witt ideal sheaves is an epimorphism. -/
instance epi_truncatedWittIdealSheafTruncate {m n : ℕ} (h : n ≤ m) :
    Epi (I.truncatedWittIdealSheafTruncate p h) :=
  TopCat.Sheaf.epi_of_isBasis X.isBasis_affineOpens _ fun U _ ↦
    I.truncatedWittIdealSheafTruncate_hom_app_surjective p h U

/-- The truncation `WI → WₙI` of Witt ideal sheaves is an epimorphism. -/
instance epi_wittIdealSheafTruncate (n : ℕ) : Epi (I.wittIdealSheafTruncate p n) :=
  TopCat.Sheaf.epi_of_isBasis X.isBasis_affineOpens _ fun U _ ↦
    I.wittIdealSheafTruncate_hom_app_surjective p n U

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
