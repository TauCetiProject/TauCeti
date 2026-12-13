/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Symplectic.Manifold.Suspension.AlmostComplex
import TauCeti.Geometry.Manifold.Diffeomorph.Endomorphism
import TauCeti.Geometry.Manifold.Diffeomorph.IteratedFDeriv

/-!
# The seam identities to every order, and smoothness along the seams

Let `φ` be a diffeomorphism of a manifold `M` and let `Y_φ = (ℝ × M) / ((t, x) ∼ (t + 1, φ⁻¹ x))`
be its mapping torus, with `X_φ = (ℝ / ℤ)_s × Y_φ`. A block almost complex structure on `X_φ`
descends from a vertical family `K_((s,t),x)` of almost complex structures on `T_x M` which is
periodic in `s`, `K_((s + 1, t), x) = K_((s, t), x)`, and satisfies the *seam identity*

`dφ⁻¹_x ∘ K_((s, t), x) = K_((s, t + 1), φ⁻¹ x) ∘ dφ⁻¹_x`

(`TauCeti.SmoothMappingTorus.suspensionAlmostComplexStructure`). Relative constructions prescribe
such families only over deck-invariant open subsets of `(ℝ × ℝ) × M`, with the seam identity
required there (`TauCeti.SmoothMappingTorus.exists_verticalFamily_iUnion`).

This file shows that the seam identity then holds for the whole time-jet of the family, to every
order. The statements concern an arbitrary family `A_(q, x)` of endomorphisms of the tangent
spaces of `M`, indexed by the time plane `q = (s, t) ∈ ℝ × ℝ`, so that they apply to vertical
complex structures, `A_(q, x) = K_(q, x)`, as well as to other prescribed vertical tensors. Fix `x`
and read the family over `x` as the map `q ↦ A_(q, x)` from the time plane to the endomorphisms of
`T_x M`. Its `k`-th iterated derivative `D^k A_(·, x)(q)`, a `k`-linear map on `ℝ × ℝ`
with values in `End(T_x M)`, is its jet of order `k` at `q`. If the seam identity holds at all times
near `q`, then for every `k`, all directions `m = (m₁, …, m_k)` and all `v ∈ T_x M`

`dφ⁻¹_x (D^k A_(·, x)(q)(m) v) = D^k A_(·, φ⁻¹ x)(q + (0, 1))(m) (dφ⁻¹_x v)`

(`TauCeti.SmoothMappingTorus.mfderiv_symm_iteratedFDeriv_apply_of_eventually`): the seam identity
for the jets, with the same conjugation by `dφ⁻¹_x` at every order. Near `q` the seam identity says
`A_(q' + (0, 1), φ⁻¹ x) = dφ⁻¹_x ∘ A_(q', x) ∘ (dφ⁻¹_x)⁻¹`, so the family over `φ⁻¹ x`, translated
by `(0, 1)`, is the family over `x` followed by a continuous linear automorphism of the space of
operators, conjugation by the invertible `dφ⁻¹_x`; iterated derivatives commute with translations
of the variable and with continuous linear equivalences. No smoothness of the family is needed,
and the argument works for any diffeomorphism `ψ` of `M`, any parameter space and any shift `c`
(`Diffeomorph.mfderiv_iteratedFDeriv_apply_of_eventually`). The same holds on any open set `V`,
deck-invariant or not (`TauCeti.SmoothMappingTorus.mfderiv_symm_iteratedFDeriv_apply_of_isOpen`),
where conversely the identity of order zero is the seam identity itself, so the seam identity on
`V` is equivalent to the seam identity for the jets of every order on `V`
(`forall_mfderiv_symm_apply_iff_forall_mfderiv_symm_iteratedFDeriv_apply`, in the namespace
`TauCeti.SmoothMappingTorus`). The derivatives `∂_t^k A` in the time `t` alone satisfy the seam
identity too (`TauCeti.SmoothMappingTorus.mfderiv_symm_iteratedDeriv_apply_of_eventually`).
Periodicity in `s` passes to the jets by `Function.Periodic.iteratedFDeriv`.

When the seam identity holds everywhere, it propagates along the forward iterates of the seam:
`d(φ^(-k))_x ∘ A_(q, x) = A_(q + (0, k), φ^(-k) x) ∘ d(φ^(-k))_x` for `k ∈ ℕ`
(`TauCeti.SmoothMappingTorus.mfderiv_iterate_symm_apply_eq_apply_mfderiv`). Together with
periodicity in `s`, the jets are then compatible with every deck transformation
`((s, t), x) ↦ ((s + n, t + k), φ^(-k) x)` of the covering `(ℝ × ℝ) × M → X_φ`: the jet at
`(q + (n, k), φ^(-k) x)` is the jet at `(q, x)` conjugated by `d(φ^(-k))_x`
(`TauCeti.SmoothMappingTorus.mfderiv_inv_pow_iteratedFDeriv_apply_of_seam`); exchanging the two
points covers `k < 0`. So the time-jets at the seams `t ∈ ℤ` of the mapping torus are all
determined by the jets at `t = 0`, through the seam rule.

The same conjugation propagates smoothness. The seam identity says that `dφ⁻¹_x` conjugates the
family at `(q, x)` to the family at `(q + (0, 1), φ⁻¹ x)`, and conversely `dφ_x` conjugates it to
the family at `(q - (0, 1), φ x)`
(`TauCeti.SmoothMappingTorus.mfderiv_apply_eq_apply_mfderiv_of_seam`). Smoothness of the family,
as a section of the endomorphism bundle along `(ℝ × ℝ) × M → M`, near one point therefore gives
smoothness near the other (`Diffeomorph.contMDiffAt_of_mfderiv_apply_eq`). Every time is an
integer translate of a time in a slab `a < t < b` of width more than one, so a seam-compatible
family which is smooth on such a slab is smooth everywhere
(`TauCeti.SmoothMappingTorus.contMDiff_of_seam_of_contMDiffOn_Ioo`).

## Main results

The declarations are in the namespace `TauCeti.SmoothMappingTorus`.

* `mfderiv_symm_iteratedFDeriv_apply_of_eventually`: the seam identity near a time `q` gives the
  seam identity for the jets of every order at `q`; `mfderiv_symm_iteratedFDeriv_apply_of_seam`
  and `mfderiv_symm_iteratedFDeriv_apply_of_isOpen` are its global and open-set forms.
* `forall_mfderiv_symm_apply_iff_forall_mfderiv_symm_iteratedFDeriv_apply`: on an open set, the
  seam identity is equivalent to the seam identity for the jets of every order.
* `mfderiv_symm_iteratedDeriv_apply_of_eventually`: the same for the derivatives in the time `t`
  alone.
* `mfderiv_inv_pow_iteratedFDeriv_apply_of_seam`: with periodicity in `s`, the jets of a
  seam-compatible family are compatible with every deck transformation.
* `mfderiv_apply_eq_apply_mfderiv_of_seam`: the seam identity read backwards, through `dφ`.
* `contMDiff_of_seam_of_contMDiffOn_Ioo`: a seam-compatible family smooth on a slab of times of
  width more than one is smooth everywhere.

## References

* Michael Hutchings and Michael Sullivan, *The periodic Floer homology of a Dehn twist*, Algebraic
  & Geometric Topology 5 (2005), 301–354, Section 2 (admissible almost complex structures on
  `ℝ × Y_φ`).
-/

public noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  (φ : M ≃ₘ⟮I, I⟯ M)

/-! ### The seam identity for jets -/

section Seam

variable {A : ℝ × ℝ → M → E →L[ℝ] E} {φ}

/-- **The seam identity to every order.** If a family `A_(q, x)` of endomorphisms of the tangent
spaces of `M`, indexed by the time plane, satisfies the seam identity
`dφ⁻¹_x ∘ A_(q', x) = A_(q' + (0, 1), φ⁻¹ x) ∘ dφ⁻¹_x` for all times `q'` near `q`, its jets of
every order `k` in the time plane satisfy it at `q`:
`dφ⁻¹_x ∘ D^k A_(·, x)(q)(m) = D^k A_(·, φ⁻¹ x)(q + (0, 1))(m) ∘ dφ⁻¹_x`. -/
theorem mfderiv_symm_iteratedFDeriv_apply_of_eventually {q : ℝ × ℝ} {x : M}
    (h : ∀ᶠ q' in 𝓝 q, ∀ v : TangentSpace I x, mfderiv I I φ.symm x (A q' x v) =
      A (q' + (0, 1)) (φ.symm x) (mfderiv I I φ.symm x v))
    (k : ℕ) (m : Fin k → ℝ × ℝ) (v : TangentSpace I x) :
    mfderiv I I φ.symm x (iteratedFDeriv ℝ k (fun q' ↦ A q' x) q m v) =
      iteratedFDeriv ℝ k (fun q' ↦ A q' (φ.symm x)) (q + (0, 1)) m (mfderiv I I φ.symm x v) :=
  φ.symm.mfderiv_iteratedFDeriv_apply_of_eventually (by simp) h k m v

/-- **The seam identity to every order, everywhere.** For a family satisfying the seam identity
at all points, the jets of every order satisfy it at all points. -/
theorem mfderiv_symm_iteratedFDeriv_apply_of_seam
    (ht : ∀ q x (v : TangentSpace I x),
      mfderiv I I φ.symm x (A q x v) = A (q + (0, 1)) (φ.symm x) (mfderiv I I φ.symm x v))
    (q : ℝ × ℝ) (x : M) (k : ℕ) (m : Fin k → ℝ × ℝ) (v : TangentSpace I x) :
    mfderiv I I φ.symm x (iteratedFDeriv ℝ k (fun q' ↦ A q' x) q m v) =
      iteratedFDeriv ℝ k (fun q' ↦ A q' (φ.symm x)) (q + (0, 1)) m (mfderiv I I φ.symm x v) :=
  mfderiv_symm_iteratedFDeriv_apply_of_eventually (Eventually.of_forall fun q' ↦ ht q' x) k m v

/-- If a family satisfies the seam identity on an open set `V ⊆ (ℝ × ℝ) × M`, the seam identity
for its jets of every order holds at every point of `V`. -/
theorem mfderiv_symm_iteratedFDeriv_apply_of_isOpen {V : Set ((ℝ × ℝ) × M)} (hV : IsOpen V)
    (ht : ∀ p ∈ V, ∀ v : TangentSpace I p.2, mfderiv I I φ.symm p.2 (A p.1 p.2 v) =
      A (p.1 + (0, 1)) (φ.symm p.2) (mfderiv I I φ.symm p.2 v))
    {q : ℝ × ℝ} {x : M} (hqx : (q, x) ∈ V) (k : ℕ) (m : Fin k → ℝ × ℝ) (v : TangentSpace I x) :
    mfderiv I I φ.symm x (iteratedFDeriv ℝ k (fun q' ↦ A q' x) q m v) =
      iteratedFDeriv ℝ k (fun q' ↦ A q' (φ.symm x)) (q + (0, 1)) m (mfderiv I I φ.symm x v) := by
  have hV' : IsOpen ((fun q' : ℝ × ℝ ↦ (q', x)) ⁻¹' V) := hV.preimage (by fun_prop)
  exact mfderiv_symm_iteratedFDeriv_apply_of_eventually
    (eventually_of_mem (hV'.mem_nhds hqx) fun q' hq' ↦ ht (q', x) hq') k m v

variable (φ) in
/-- On an open set `V ⊆ (ℝ × ℝ) × M`, a family satisfies the seam identity exactly when its jets
of every order satisfy it: the identity of order zero is the seam identity. -/
theorem forall_mfderiv_symm_apply_iff_forall_mfderiv_symm_iteratedFDeriv_apply
    {V : Set ((ℝ × ℝ) × M)} (hV : IsOpen V) :
    (∀ p ∈ V, ∀ v : TangentSpace I p.2, mfderiv I I φ.symm p.2 (A p.1 p.2 v) =
      A (p.1 + (0, 1)) (φ.symm p.2) (mfderiv I I φ.symm p.2 v)) ↔
    ∀ p ∈ V, ∀ (k : ℕ) (m : Fin k → ℝ × ℝ) (v : TangentSpace I p.2),
      mfderiv I I φ.symm p.2 (iteratedFDeriv ℝ k (fun q' ↦ A q' p.2) p.1 m v) =
        iteratedFDeriv ℝ k (fun q' ↦ A q' (φ.symm p.2)) (p.1 + (0, 1)) m
          (mfderiv I I φ.symm p.2 v) := by
  refine ⟨fun ht p hp k m v ↦ mfderiv_symm_iteratedFDeriv_apply_of_isOpen hV ht hp k m v,
    fun h p hp v ↦ ?_⟩
  simpa only [iteratedFDeriv_zero_apply] using h p hp 0 ![] v

/-- **The seam identity for the time derivatives.** If a family satisfies the seam identity at the
times `(s, t')` for `t'` near `t`, its derivatives of every order `k` in the time `t` alone satisfy
it at `(s, t)`. -/
theorem mfderiv_symm_iteratedDeriv_apply_of_eventually {s t : ℝ} {x : M}
    (h : ∀ᶠ t' in 𝓝 t, ∀ v : TangentSpace I x, mfderiv I I φ.symm x (A (s, t') x v) =
      A (s, t' + 1) (φ.symm x) (mfderiv I I φ.symm x v))
    (k : ℕ) (v : TangentSpace I x) :
    mfderiv I I φ.symm x (iteratedDeriv k (fun t' ↦ A (s, t') x) t v) =
      iteratedDeriv k (fun t' ↦ A (s, t') (φ.symm x)) (t + 1) (mfderiv I I φ.symm x v) := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  exact φ.symm.mfderiv_iteratedFDeriv_apply_of_eventually (by simp)
    (A := fun t' y ↦ A (s, t') y) h k _ v

end Seam

/-! ### All deck transformations -/

section Deck

variable {A : ℝ × ℝ → M → E →L[ℝ] E}
variable {φ}

/-- **The jets along every seam.** For a family periodic in `s` and seam-compatible, the jets of
every order are compatible with every deck transformation
`((s, t), x) ↦ ((s + n, t + k), φ^(-k) x)`, `n ∈ ℤ`, `k ∈ ℕ`: the jet at `(q + (n, k), φ^(-k) x)`
is the jet at `(q, x)` conjugated by `d(φ^(-k))_x`. Exchanging the two points covers the deck
transformations with `k < 0`. -/
theorem mfderiv_inv_pow_iteratedFDeriv_apply_of_seam (hs : ∀ q x, A (q + (1, 0)) x = A q x)
    (ht : ∀ q x (v : TangentSpace I x),
      mfderiv I I φ.symm x (A q x v) = A (q + (0, 1)) (φ.symm x) (mfderiv I I φ.symm x v))
    (n : ℤ) (k : ℕ) (q : ℝ × ℝ) (x : M) (j : ℕ) (m : Fin j → ℝ × ℝ) (v : TangentSpace I x) :
    mfderiv I I (⇑(φ⁻¹ ^ k)) x (iteratedFDeriv ℝ j (fun q' ↦ A q' x) q m v) =
      iteratedFDeriv ℝ j (fun q' ↦ A q' ((φ⁻¹ ^ k) x)) (q + ((n : ℝ), (k : ℝ))) m
        (mfderiv I I (⇑(φ⁻¹ ^ k)) x v) := by
  refine (φ⁻¹ ^ k).mfderiv_iteratedFDeriv_apply_of_eventually (by simp)
    (Eventually.of_forall fun q' w ↦ ?_) j m v
  have hper : Function.Periodic (fun q'' ↦ A q'' ((φ⁻¹ ^ k) x)) ((1 : ℝ), (0 : ℝ)) :=
    fun q'' ↦ hs q'' _
  rw [show q' + ((n : ℝ), (k : ℝ)) = q' + (0, (k : ℝ)) + n • ((1 : ℝ), (0 : ℝ)) by
      ext <;> simp [add_comm],
    show A (q' + (0, (k : ℝ)) + n • ((1 : ℝ), (0 : ℝ))) ((φ⁻¹ ^ k) x) =
      A (q' + (0, (k : ℝ))) ((φ⁻¹ ^ k) x) from hper.zsmul n _,
    Diffeomorph.coe_pow, Diffeomorph.coe_inv]
  exact mfderiv_iterate_symm_apply_eq_apply_mfderiv (A := fun q y ↦ A q y) ht k q' x w

end Deck

/-! ### Smoothness from a slab of times -/

section Slab

variable {A : ℝ × ℝ → M → E →L[ℝ] E} {φ}

/-- A family satisfying the seam identity of `φ` is intertwined by `dφ` with its translate by one
unit of time backwards: `dφ_x ∘ A_(q, x) = A_(q - (0, 1), φ x) ∘ dφ_x`. -/
theorem mfderiv_apply_eq_apply_mfderiv_of_seam
    (ht : ∀ q x (v : TangentSpace I x),
      mfderiv I I φ.symm x (A q x v) = A (q + (0, 1)) (φ.symm x) (mfderiv I I φ.symm x v))
    (q : ℝ × ℝ) (x : M) (v : TangentSpace I x) :
    mfderiv I I φ x (A q x v) = A (q + (0, -1)) (φ x) (mfderiv I I φ x v) := by
  have h := ht (q + (0, -1)) (φ x) (mfderiv I I φ x v)
  rw [φ.mfderiv_symm_apply_mfderiv_apply (by simp) x v, φ.symm_apply_apply,
    show q + (0, -1) + (0, 1) = q by ext <;> simp] at h
  rw [← h]
  exact φ.mfderiv_apply_mfderiv_symm_apply (by simp) x _

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- **Smoothness spreads from a slab of times along the seams.** Let a family `A_(q, x)` of
endomorphisms of the tangent spaces of `M`, indexed by the time plane `q = (s, t)`, satisfy the
seam identity `dφ⁻¹_x ∘ A_(q, x) = A_(q + (0, 1), φ⁻¹ x) ∘ dφ⁻¹_x`. If it is `C^n`, as a section of
the endomorphism bundle along `(ℝ × ℝ) × M → M`, on a slab `a < t < b` of width more than one, it
is `C^n` everywhere: each time is an integer translate of a time in the slab, and the seam
identity conjugates the family there by the differential of a power of `φ`. -/
theorem contMDiff_of_seam_of_contMDiffOn_Ioo {n : ℕ∞}
    (ht : ∀ q x (v : TangentSpace I x),
      mfderiv I I φ.symm x (A q x v) = A (q + (0, 1)) (φ.symm x) (mfderiv I I φ.symm x v))
    {a b : ℝ} (hab : a + 1 < b)
    (hA : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun r : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) r.2 (A r.1 r.2))
      {r | r.1.2 ∈ Ioo a b}) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun r : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) r.2 (A r.1 r.2)) := by
  have hn : (n : ℕ∞ω) + 1 ≤ ∞ := by exact_mod_cast (le_top : n + 1 ≤ ⊤)
  have hshift (c : ℝ × ℝ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) n fun q : ℝ × ℝ ↦ q + c :=
    (contDiff_id.add contDiff_const).contMDiff
  -- The family is smooth on every translate `a + k < t < b + k` of the slab.
  have hslab (k : ℤ) (r : (ℝ × ℝ) × M) (hr : r.1.2 ∈ Ioo (a + k) (b + k)) :
      ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
        (fun r : (ℝ × ℝ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) r.2 (A r.1 r.2)) r := by
    induction k using Int.induction_on generalizing r with
    | zero =>
      simp only [Int.cast_zero, add_zero] at hr
      exact hA.contMDiffAt ((isOpen_Ioo.preimage (by fun_prop)).mem_nhds hr)
    | succ k ih =>
      -- `dφ` conjugates the family at `r` to the family one unit of time earlier.
      refine φ.contMDiffAt_of_mfderiv_apply_eq hn (g := fun q ↦ q + (0, -1))
        (Eventually.of_forall fun r' w ↦ mfderiv_apply_eq_apply_mfderiv_of_seam ht r'.1 r'.2 w)
        (hshift _).contMDiffAt (ih _ ?_)
      push_cast at hr ⊢
      constructor <;> simp only [Prod.snd_add] <;> linarith [hr.1, hr.2]
    | pred k ih =>
      -- `dφ⁻¹` conjugates the family at `r` to the family one unit of time later.
      refine φ.symm.contMDiffAt_of_mfderiv_apply_eq hn (g := fun q ↦ q + (0, 1))
        (Eventually.of_forall fun r' w ↦ ht r'.1 r'.2 w) (hshift _).contMDiffAt (ih _ ?_)
      push_cast at hr ⊢
      constructor <;> simp only [Prod.snd_add] <;> linarith [hr.1, hr.2]
  -- Every time is an integer translate of a time in the middle of the slab.
  intro r
  refine hslab ⌊r.1.2 - (a + b - 1) / 2⌋ r ⟨?_, ?_⟩
  · linarith [Int.floor_le (r.1.2 - (a + b - 1) / 2)]
  · linarith [Int.lt_floor_add_one (r.1.2 - (a + b - 1) / 2)]

end Slab

end TauCeti.SmoothMappingTorus
