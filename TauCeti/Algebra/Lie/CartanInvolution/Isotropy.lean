/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import TauCeti.Algebra.Lie.CartanInvolution.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# The isotropy representation of `𝔨` on `𝔭`

Let `θ` be a Cartan involution of a Lie algebra `L` over an ordered field, with Cartan decomposition
`L = 𝔨 ⊕ 𝔭`. The fixed subalgebra `𝔨` acts on `𝔭` by `ad`; for the Lie algebra of a real Lie group
`G` with maximal compact subgroup `K`, this is the differential of the isotropy representation of
`K` on the tangent space `𝔭` of the symmetric space `G ⧸ K` at its base point.

Every `𝔨`-stable subspace `V` of `𝔭` is cut out of `𝔭` by an ideal of `L`, namely `V + [V, V]`.
Indeed, let `W` be the Killing-orthogonal complement of `V` in `𝔭`, which is again `𝔨`-stable. For
`v ∈ V` and `w ∈ W` the bracket `c = [v, w]` lies in `𝔨`, and `B(c, c) = B(v, [w, c]) = 0`
because `[w, c] ∈ W`, so `c = 0` since `B` is negative definite on `𝔨`. So `[V, W] = 0`, and the
Jacobi identity shows that `V + [V, V]` is stable under `𝔨`, `V` and `W`, which together span `L`.
Since `[V, V] ⊆ 𝔨`, this ideal meets `𝔭` in `V`.

Consequently, for a simple `L` the representation of `𝔨` on `𝔭` is irreducible: its only stable
subspaces are `0` and `𝔭`. For a real simple Lie algebra of noncompact type `𝔭 ≠ 0`, and this is
the irreducibility of the isotropy representation of an irreducible Riemannian symmetric space of
noncompact type.

## Main results

* `LieEquiv.IsCartanInvolution.lie_eq_zero_of_forall_killingForm_eq_zero`: an element of `𝔭`
  Killing-orthogonal to a `𝔨`-stable subspace `W ⊆ 𝔭` commutes with `W`.
* `LieEquiv.IsCartanInvolution.exists_lieIdeal_inf_cartanP_eq`: every `𝔨`-stable subspace of `𝔭`
  is the intersection of `𝔭` with an ideal.
* `LieEquiv.IsCartanInvolution.eq_bot_or_eq_cartanP_of_forall_lie_mem`: for simple `L`, the only
  `𝔨`-stable subspaces of `𝔭` are `0` and `𝔭`.

## References

* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Chapter VIII, §5,
  Proposition 5.1.
* J.-H. Eschenburg, *Lecture Notes on Symmetric Spaces*, §7.
-/

public section

open LieAlgebra LieModule

namespace LieEquiv.IsCartanInvolution

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] {θ : L ≃ₗ⁅K⁆ L}

/-- **An element of `𝔭` Killing-orthogonal to a `𝔨`-stable subspace `W` of `𝔭` commutes with
`W`.** For `x ∈ 𝔭` and `y ∈ W` the bracket `c = [x, y]` lies in `𝔨`, and `B(c, c) = B(x, [y, c])`
vanishes because `[y, c] ∈ W`; since `B` is negative definite on `𝔨`, `c = 0`. -/
theorem lie_eq_zero_of_forall_killingForm_eq_zero (hθ : θ.IsCartanInvolution)
    {W : Submodule K L} (hW : W ≤ θ.cartanP)
    (hWk : ∀ z ∈ θ.toLieHom.fixedSubalgebra, ∀ y ∈ W, ⁅z, y⁆ ∈ W) {x y : L}
    (hx : x ∈ θ.cartanP) (hxW : ∀ w ∈ W, killingForm K L x w = 0) (hy : y ∈ W) :
    ⁅x, y⁆ = 0 := by
  have hc := lie_mem_fixedSubalgebra_of_mem_cartanP hx (hW hy)
  by_contra hne
  have hneg := hθ.killingForm_apply_self_neg_of_mem_fixedSubalgebra hc hne
  rw [traceForm_apply_lie_apply, ← lie_skew, map_neg, hxW _ (hWk _ hc y hy), neg_zero] at hneg
  exact hneg.false

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The Killing-orthogonal complement in `𝔭` of a `𝔨`-stable subspace `V` is `𝔨`-stable. -/
private theorem lie_mem_orthogonal_inf_cartanP {V : Submodule K L}
    (hVk : ∀ z ∈ θ.toLieHom.fixedSubalgebra, ∀ y ∈ V, ⁅z, y⁆ ∈ V) {z w : L}
    (hz : z ∈ θ.toLieHom.fixedSubalgebra) (hw : w ∈ (killingForm K L).orthogonal V ⊓ θ.cartanP) :
    ⁅z, w⁆ ∈ (killingForm K L).orthogonal V ⊓ θ.cartanP := by
  refine ⟨(LinearMap.BilinForm.mem_orthogonal_iff).2 fun v hv ↦ ?_, lie_mem_cartanP hz hw.2⟩
  have h := (LinearMap.BilinForm.mem_orthogonal_iff.1 hw.1) _ (hVk z hz v hv)
  rwa [traceForm_apply_lie_apply', neg_eq_zero] at h

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- If `ad x` maps `V` and all brackets `[a, b]` with `a, b ∈ V` into `V + [V, V]`, then it
preserves `V + [V, V]`. -/
private theorem lie_mem_sup_span_image2 {V : Submodule K L} {x : L}
    (hV' : ∀ y ∈ V, ⁅x, y⁆ ∈ V ⊔ Submodule.span K (Set.image2 (fun a b : L ↦ ⁅a, b⁆) V V))
    (hS' : ∀ a ∈ V, ∀ b ∈ V,
      ⁅x, ⁅a, b⁆⁆ ∈ V ⊔ Submodule.span K (Set.image2 (fun a b : L ↦ ⁅a, b⁆) V V))
    {y : L} (hy : y ∈ V ⊔ Submodule.span K (Set.image2 (fun a b : L ↦ ⁅a, b⁆) V V)) :
    ⁅x, y⁆ ∈ V ⊔ Submodule.span K (Set.image2 (fun a b : L ↦ ⁅a, b⁆) V V) := by
  obtain ⟨v, hv, s, hs, rfl⟩ := Submodule.mem_sup.1 hy
  clear hy
  rw [lie_add]
  refine add_mem (hV' v hv) ?_
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hs
    exact hS' a ha b hb
  | zero => rw [lie_zero]; exact zero_mem _
  | add s t _ _ hs ht => rw [lie_add]; exact add_mem hs ht
  | smul c s _ hs => rw [lie_smul]; exact Submodule.smul_mem _ c hs

/-- For a subspace `V` of `𝔭`, the Lie algebra is spanned by `𝔨`, `V` and the Killing-orthogonal
complement of `V` in `𝔭`. -/
private theorem fixedSubalgebra_sup_sup_orthogonal_inf_cartanP (hθ : θ.IsCartanInvolution)
    {V : Submodule K L} (hV : V ≤ θ.cartanP) :
    θ.toLieHom.fixedSubalgebra.toSubmodule ⊔ V ⊔ (killingForm K L).orthogonal V ⊓ θ.cartanP =
      ⊤ := by
  have := hθ.finiteDimensional
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨k, hk, p, hp, rfl⟩ := Submodule.mem_sup.1
    (hθ.isCompl_fixedSubalgebra_cartanP.sup_eq_top ▸ Submodule.mem_top (x := x))
  have hcompl := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
    (LieModule.traceForm_isSymm K L L).isRefl (hθ.nondegenerate_killingForm_restrict hV)
  obtain ⟨v, hv, u, hu, rfl⟩ := Submodule.mem_sup.1 (hcompl.sup_eq_top ▸ Submodule.mem_top (x := p))
  have hu𝔭 : u ∈ θ.cartanP := by
    simpa using θ.cartanP.sub_mem hp (hV hv)
  rw [← add_assoc]
  exact Submodule.add_mem_sup (Submodule.add_mem_sup hk hv) ⟨hu, hu𝔭⟩

/-- **Every `𝔨`-stable subspace of `𝔭` is cut out by an ideal.** For a Cartan involution `θ` and a
subspace `V` of `𝔭` stable under `ad 𝔨`, there is an ideal `I` of `L`, namely `V + [V, V]`, with
`I ∩ 𝔭 = V`. -/
theorem exists_lieIdeal_inf_cartanP_eq (hθ : θ.IsCartanInvolution) {V : Submodule K L}
    (hV : V ≤ θ.cartanP) (hVk : ∀ z ∈ θ.toLieHom.fixedSubalgebra, ∀ y ∈ V, ⁅z, y⁆ ∈ V) :
    ∃ I : LieIdeal K L, LieSubmodule.toSubmodule I ⊓ θ.cartanP = V := by
  set 𝔨 := θ.toLieHom.fixedSubalgebra
  set W := (killingForm K L).orthogonal V ⊓ θ.cartanP
  set S := Submodule.span K (Set.image2 (fun x y : L ↦ ⁅x, y⁆) V V)
  have hS𝔨 : S ≤ 𝔨.toSubmodule := Submodule.span_le.2 <| Set.image2_subset_iff.2 fun x hx y hy ↦
    lie_mem_fixedSubalgebra_of_mem_cartanP (hV hx) (hV hy)
  have hbr {x y : L} (hx : x ∈ V) (hy : y ∈ V) : ⁅x, y⁆ ∈ S :=
    Submodule.subset_span (Set.mem_image2_of_mem hx hy)
  -- `[V, W] = 0`
  have hWV {v w : L} (hv : v ∈ V) (hw : w ∈ W) : ⁅w, v⁆ = 0 := by
    rw [← lie_skew, hθ.lie_eq_zero_of_forall_killingForm_eq_zero inf_le_right
      (fun _ hz _ hy ↦ lie_mem_orthogonal_inf_cartanP hVk hz hy) (hV hv)
      (fun w hw ↦ (LinearMap.BilinForm.mem_orthogonal_iff.1 hw.1) v hv) hw, neg_zero]
  -- `ad x` preserves `V + [V, V]` for `x` in `𝔨`, `V` and `W`, which together span `L`
  have hlie {x y : L} (hy : y ∈ V ⊔ S) : ⁅x, y⁆ ∈ V ⊔ S := by
    obtain ⟨_, hzv, w, hw, rfl⟩ := Submodule.mem_sup.1
      (fixedSubalgebra_sup_sup_orthogonal_inf_cartanP hθ hV ▸ Submodule.mem_top (x := x))
    obtain ⟨z, hz, v, hv, rfl⟩ := Submodule.mem_sup.1 hzv
    rw [add_lie, add_lie]
    refine add_mem (add_mem ?_ ?_) ?_
    · refine lie_mem_sup_span_image2 (fun y hy ↦ Submodule.mem_sup_left (hVk z hz y hy))
        (fun a ha b hb ↦ ?_) hy
      rw [leibniz_lie]
      exact Submodule.mem_sup_right (add_mem (hbr (hVk z hz a ha) hb) (hbr ha (hVk z hz b hb)))
    · refine lie_mem_sup_span_image2 (fun y hy ↦ Submodule.mem_sup_right (hbr hv hy))
        (fun a ha b hb ↦ ?_) hy
      rw [← lie_skew]
      exact Submodule.mem_sup_left (neg_mem (hVk _ (hS𝔨 (hbr ha hb)) v hv))
    · refine lie_mem_sup_span_image2 (fun y hy ↦ by rw [hWV hy hw]; exact zero_mem _)
        (fun a ha b hb ↦ ?_) hy
      rw [leibniz_lie, hWV ha hw, hWV hb hw, zero_lie, lie_zero, add_zero]
      exact zero_mem _
  -- since `[V, V] ⊆ 𝔨`, the ideal `V + [V, V]` meets `𝔭` in `V`
  refine ⟨{ toSubmodule := V ⊔ S, lie_mem := hlie },
    le_antisymm (fun p ⟨hp, hp𝔭⟩ ↦ ?_) fun v hv ↦ ⟨Submodule.mem_sup_left hv, hV hv⟩⟩
  obtain ⟨v, hv, s, hs, rfl⟩ := Submodule.mem_sup.1 hp
  have hs𝔭 : s ∈ θ.cartanP := by simpa using θ.cartanP.sub_mem hp𝔭 (hV hv)
  have hs0 : s = 0 := (Submodule.disjoint_def.1 hθ.isCompl_fixedSubalgebra_cartanP.disjoint) s
    (hS𝔨 hs) hs𝔭
  rwa [hs0, add_zero]

/-- **The isotropy representation of a simple Lie algebra is irreducible.** For a Cartan involution
of a simple Lie algebra, the only subspaces of `𝔭` stable under `ad 𝔨` are `0` and `𝔭`. -/
theorem eq_bot_or_eq_cartanP_of_forall_lie_mem [IsSimple K L] (hθ : θ.IsCartanInvolution)
    {V : Submodule K L} (hV : V ≤ θ.cartanP)
    (hVk : ∀ z ∈ θ.toLieHom.fixedSubalgebra, ∀ y ∈ V, ⁅z, y⁆ ∈ V) :
    V = ⊥ ∨ V = θ.cartanP := by
  obtain ⟨I, hI⟩ := hθ.exists_lieIdeal_inf_cartanP_eq hV hVk
  rcases IsSimple.eq_bot_or_eq_top I with rfl | rfl
  · left
    rw [← hI, LieSubmodule.bot_toSubmodule, bot_inf_eq]
  · right
    rw [← hI, LieSubmodule.top_toSubmodule, top_inf_eq]

end LieEquiv.IsCartanInvolution
