/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
import TauCeti.Algebra.AlgebraicGroup.Representation.Normal.ShortExact

/-!
# Extensions of unipotent groups are unipotent

Let `1 → N → G → Q → 1` be a short exact sequence of affine groups over a field `k`, given on
coordinate Hopf algebras by `p : O(Q) → O(G)` and `i : O(G) → O(N)`
(`TauCeti.CommHopfAlgCat.IsShortExact`). If `N` and `Q` are unipotent, in the comodule sense
`TauCeti.unipotentCommHopfAlgProperty` that every nonzero finite-dimensional representation has a
nonzero fixed vector, then so is `G` (Milne, Corollary 14.7).

Let `M` be a nonzero finite-dimensional representation of `G`. The vectors of `M` fixed by `N`
form a subrepresentation `M^N` of `G` on which `G` acts through `Q`
(`TauCeti.CommHopfAlgCat.IsShortExact.fixedSubcomodule` and
`TauCeti.CommHopfAlgCat.IsShortExact.existsUnique_comoduleFactor`). It is nonzero because `N` is
unipotent. As `Q` is unipotent, `M^N` has a nonzero vector fixed by `Q`, and it is then fixed by
`G`.

No smoothness, reducedness or finite type is assumed. Together with
`TauCeti.unipotentCommHopfAlgProperty.of_injective`, which gives unipotence of the quotient `Q`,
this is the extension part of the stability of unipotence under subgroups, quotients and
extensions.

## Main declarations

* `TauCeti.unipotentCommHopfAlgProperty.of_isShortExact`: an extension of a unipotent group by a
  unipotent group is unipotent.

## References

* J. S. Milne, *Algebraic Groups* (2017), Corollary 14.7, p. 282.
-/

public section

open scoped TensorProduct

open CategoryTheory

namespace TauCeti

open Comodule

universe u v

variable {k : Type u} [Field k] {Q G N : _root_.CommHopfAlgCat.{v} k}

namespace CommHopfAlgCat.IsShortExact

variable {p : Q ⟶ G} {i : G ⟶ N}

/-- A nonzero representation of `G` has a nonzero vector fixed by a unipotent `N`. -/
private theorem nontrivial_fixedSubcomodule (h : IsShortExact p i)
    (hN : unipotentCommHopfAlgProperty k N) (M : Type u) [AddCommGroup M] [Module k M]
    [Comodule k G M] [FiniteDimensional k M] [Nontrivial M] :
    Nontrivial (h.fixedSubcomodule M) := by
  let _ : Comodule k N M := Corestrict (i.hom : G →ₗc[k] N)
  obtain ⟨v, hv, hvc⟩ :=
    hasNonzeroFixedVector_iff.mp ((unipotentCommHopfAlgProperty_iff k N).mp hN M)
  rw [Comodule.corestrict_coact_apply, ← LinearMap.lTensor_def] at hvc
  exact ⟨⟨⟨v, h.mem_fixedSubcomodule_iff.mpr hvc⟩, 0, fun h0 ↦ hv (congrArg Subtype.val h0)⟩⟩

end CommHopfAlgCat.IsShortExact

namespace unipotentCommHopfAlgProperty

/-- **An extension of a unipotent group by a unipotent group is unipotent.** If
`1 → N → G → Q → 1` is a short exact sequence of affine groups over a field, with `N` and `Q`
unipotent, then `G` is unipotent (Milne, Corollary 14.7). -/
theorem of_isShortExact {p : Q ⟶ G} {i : G ⟶ N} (h : CommHopfAlgCat.IsShortExact p i)
    (hQ : unipotentCommHopfAlgProperty k Q) (hN : unipotentCommHopfAlgProperty k N) :
    unipotentCommHopfAlgProperty k G := by
  refine (unipotentCommHopfAlgProperty_iff k G).mpr fun M _ _ _ _ _ ↦ ?_
  -- The vectors fixed by `N` form a nonzero representation of `Q`.
  have := h.nontrivial_fixedSubcomodule hN M
  obtain ⟨σ, hσ, -⟩ := h.existsUnique_comoduleFactor (M := M)
  let _ := σ
  -- A vector of it fixed by `Q` is fixed by `G`.
  obtain ⟨v, hv, hvc⟩ := hasNonzeroFixedVector_iff.mp
    ((unipotentCommHopfAlgProperty_iff k Q).mp hQ (h.fixedSubcomodule M))
  refine hasNonzeroFixedVector_iff.mpr ⟨v, fun h0 ↦ hv (ZeroMemClass.coe_eq_zero.mp h0), ?_⟩
  refine Subcomodule.coact_coe_eq_tmul_one _ ?_
  rw [← LinearMap.congr_fun hσ v, LinearMap.comp_apply, hvc, LinearMap.lTensor_tmul]
  simp

end unipotentCommHopfAlgProperty

end TauCeti
