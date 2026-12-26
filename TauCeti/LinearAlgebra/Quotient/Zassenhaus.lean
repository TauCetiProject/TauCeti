/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# The Zassenhaus lemma for submodules

Let `p`, `q`, `s` and `t` be submodules of a module `M`. A submodule `s` of `M` has an image in
the subquotient `p / q`, the classes of the elements of `p ⊓ s`. This file proves Zassenhaus'
lemma in the following form: if `p ⊓ t ≤ s`, the images of `s` and `t` in `p / q` cut out the
subquotient `(p ⊓ s) / (q ⊓ s ⊔ p ⊓ t)` of `M`. The right side is symmetric under exchanging
`(p, q)` with `(s, t)` (up to commuting `⊓` and `⊔`), and this symmetry is the classical form of
the lemma. For two filtrations `F` and `G` of `M`, each induces a filtration on the graded pieces
of the other, and the iterated graded pieces `gr^G_w gr^F_p M` and `gr^F_p gr^G_w M` agree.
`TauCeti.GradedPiece.gradedPieceInducedFiltrationComm` in
`TauCeti.Algebra.Module.Filtration.Interchange` is that interchange of associated graded
modules.

Neither `q ≤ p` nor `t ≤ s` is assumed: a subquotient `p / q` depends only on `p ⊓ q`. The
hypothesis `p ⊓ t ≤ s` cannot be dropped: in `K²` with `p = K²`, `q = K e₀`, `s = K e₁` and
`t = K (e₀ + e₁)`, the images of `s` and `t` in `p / q` are both all of `p / q`, so the left
side is zero, while the right side is `s / t`, which is `s` itself as `s ⊓ t = 0`.

## Main results

* `Submodule.Subquotient.mk_mem_map_mkQ_comap_subtype_iff`: the class of `x ∈ p` lies in the
  image of `s` in `p / q` exactly when `x ∈ p ⊓ s ⊔ q`.
* `Submodule.Subquotient.map_mkQ_comap_subtype_sup`: taking images in `p / q` preserves the join
  of `s` and `t` when `p` meets `s ⊔ t` in `p ⊓ s ⊔ p ⊓ t`.
* `Submodule.Subquotient.zassenhausEquiv`: Zassenhaus' lemma, with
  `Submodule.Subquotient.zassenhausEquiv_mk` computing it on representatives.

## References

* H. Zassenhaus, *Zum Satz von Jordan–Hölder–Schreier*, Abh. Math. Sem. Univ. Hamburg 10
  (1934), 106–108.
* M. Saito, *Modules de Hodge polarisables*, Publ. Res. Inst. Math. Sci. 24 (1988), 849–995,
  §1.1.
-/

public section

namespace Submodule

namespace Subquotient

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {p q s t : Submodule R M}

/-- Pulled back to `p` and pushed into `M`, the image of `s` in `p / q` is `p ⊓ q ⊔ p ⊓ s`. -/
private theorem map_subtype_comap_mkQ_map_mkQ_comap_subtype (s : Submodule R M) :
    (((s.comap p.subtype).map (q.comap p.subtype).mkQ).comap (q.comap p.subtype).mkQ).map
      p.subtype = p ⊓ q ⊔ p ⊓ s := by
  rw [comap_map_mkQ, map_sup, map_comap_subtype, map_comap_subtype]

/-- The class of an element `x` of `p` in `p / q` lies in the image of a submodule `s` exactly
when `x` lies in `p ⊓ s ⊔ q`. -/
theorem mk_mem_map_mkQ_comap_subtype_iff (x : p) :
    (Quotient.mk x : p.Subquotient q) ∈ (s.comap p.subtype).map (q.comap p.subtype).mkQ ↔
      (x : M) ∈ p ⊓ s ⊔ q := by
  rw [← mkQ_apply, ← mem_comap, ← comap_map_eq_of_injective p.injective_subtype (comap _ _),
    mem_comap, map_subtype_comap_mkQ_map_mkQ_comap_subtype, subtype_apply]
  -- Both sides are `x ∈ p ⊓ q ⊔ p ⊓ s`, by the modular law, as `x ∈ p`.
  have hx : (x : M) ∈ p := x.property
  rw [sup_comm, inf_comm p q, ← sup_inf_assoc_of_le _ (inf_le_left : p ⊓ s ≤ p), mem_inf]
  exact and_iff_left hx

/-- The image in `p / q` of a join `s ⊔ t` is the join of the images of `s` and `t`, provided `p`
meets `s ⊔ t` in `p ⊓ s ⊔ p ⊓ t`, as it does when `s` or `t` lies in `p`. -/
theorem map_mkQ_comap_subtype_sup (h : p ⊓ (s ⊔ t) = p ⊓ s ⊔ p ⊓ t) :
    ((s ⊔ t).comap p.subtype).map (q.comap p.subtype).mkQ =
      (s.comap p.subtype).map (q.comap p.subtype).mkQ ⊔
        (t.comap p.subtype).map (q.comap p.subtype).mkQ := by
  rw [← map_sup]
  congr 1
  apply map_injective_of_injective p.injective_subtype
  rw [map_sup, map_comap_subtype, map_comap_subtype, map_comap_subtype, h]

/-- **Zassenhaus' lemma.** If `p ⊓ t ≤ s`, the images of `s` and `t` in the subquotient `p / q`
cut out the subquotient `(p ⊓ s) / (q ⊓ s ⊔ p ⊓ t)` of `M`. The class of the class of an element
of `p ⊓ s` goes to its class (`Submodule.Subquotient.zassenhausEquiv_mk`). -/
noncomputable def zassenhausEquiv (hts : p ⊓ t ≤ s) :
    ((s.comap p.subtype).map (q.comap p.subtype).mkQ).Subquotient
        ((t.comap p.subtype).map (q.comap p.subtype).mkQ) ≃ₗ[R]
      (p ⊓ s).Subquotient (q ⊓ s ⊔ p ⊓ t) :=
  -- Pass to the subquotient `(p ⊓ q ⊔ p ⊓ s) / (p ⊓ q ⊔ p ⊓ t)` of `M`, then cut it by `p ⊓ s`.
  have hle : p ⊓ q ⊔ p ⊓ t ≤ p ⊓ q ⊔ p ⊓ s := sup_le_sup_left (le_inf inf_le_left hts) _
  have hsup : p ⊓ q ⊔ p ⊓ s ≤ (p ⊓ q ⊔ p ⊓ t) ⊔ p ⊓ s :=
    sup_le (le_sup_left.trans le_sup_left) le_sup_right
  (quotientSubquotientEquiv _ _).symm ≪≫ₗ
    subquotientEquivOfEq _ _ _ _ (map_subtype_comap_mkQ_map_mkQ_comap_subtype t)
      (map_subtype_comap_mkQ_map_mkQ_comap_subtype s) ≪≫ₗ
    (infSubquotientEquivOfLeSup hle hsup).symm ≪≫ₗ
    subquotientEquivOfEq _ _ _ _ rfl (inf_eq_right.mpr le_sup_right) ≪≫ₗ
    quotEquivOfEq _ _ (map_injective_of_injective (p ⊓ s).injective_subtype (by
      -- Both denominators meet `p ⊓ s` in `p ⊓ t ⊔ p ⊓ q ⊓ s`, by the modular law.
      have hts' : p ⊓ t ≤ p ⊓ s := le_inf inf_le_left hts
      rw [map_comap_subtype, map_comap_subtype, inf_eq_right.mpr inf_le_right, sup_comm,
        sup_inf_assoc_of_le _ hts', inf_comm (p ⊓ s), sup_comm (q ⊓ s),
        sup_inf_assoc_of_le _ hts', inf_inf_inf_comm, inf_idem, inf_inf_inf_comm, inf_idem,
        ← inf_assoc, inf_comm q p]))

/-- Zassenhaus' lemma sends the class of the class of an element `x` of `p ⊓ s` to the class of
`x`. -/
@[simp]
theorem zassenhausEquiv_mk (hts : p ⊓ t ≤ s) (x : p)
    (hx : (Quotient.mk x : p.Subquotient q) ∈ (s.comap p.subtype).map (q.comap p.subtype).mkQ)
    (hxs : (x : M) ∈ s) :
    zassenhausEquiv hts (Quotient.mk ⟨Quotient.mk x, hx⟩) = Quotient.mk ⟨x, x.property, hxs⟩ := by
  have hw : x ∈ ((s.comap p.subtype).map (q.comap p.subtype).mkQ).comap
      (q.comap p.subtype).mkQ := hx
  simp only [zassenhausEquiv, LinearEquiv.trans_apply]
  -- The representative `x` is `⟨x, hw⟩` viewed in `p`, by structure eta, and the next two steps
  -- read the representatives in that form.
  erw [quotientSubquotientEquiv_symm_mk (A := (t.comap p.subtype).map (q.comap p.subtype).mkQ)
    (B := (s.comap p.subtype).map (q.comap p.subtype).mkQ) ⟨x, hw⟩]
  rw [subquotientEquivOfEq_mk]
  have hxP : (x : M) ∈ p ⊓ q ⊔ p ⊓ s := mem_sup_right ⟨x.property, hxs⟩
  -- Likewise `⟨x, hxP⟩` is the inclusion of `x`, viewed in `(p ⊓ q ⊔ p ⊓ s) ⊓ (p ⊓ s)`.
  erw [infSubquotientEquivOfLeSup_symm_apply_mk _ _
    (⟨(x : M), hxP, x.property, hxs⟩ : ↥((p ⊓ q ⊔ p ⊓ s) ⊓ (p ⊓ s)))]
  rw [subquotientEquivOfEq_mk, quotEquivOfEq_mk]

end Subquotient

end Submodule
