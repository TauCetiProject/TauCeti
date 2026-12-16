/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.JordanChevalley
public import TauCeti.LinearAlgebra.End.AdicLocallyFinite
public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.End.LocallyNilpotent
import TauCeti.LinearAlgebra.Semisimple

/-!
# Jordan–Chevalley decomposition of locally finite endomorphisms

An endomorphism `f` of a vector space `V`, not assumed finite-dimensional, is *locally finite* when
every vector lies in a finite-dimensional `f`-stable subspace; this is
`Module.End.IsLocallyFinite f ⊥`. Translations of the coordinate ring of an affine group, and more
generally the action of a point on any comodule, are of this kind.

Over a perfect field, a locally finite endomorphism is uniquely the sum `f = n + s` of a locally
nilpotent endomorphism `n` and a semisimple endomorphism `s` that commute, and a locally finite
automorphism is uniquely the product `g = s * u` of a semisimple automorphism `s` and a locally
unipotent automorphism `u` that commute. Here `n` is *locally nilpotent* when every vector is
killed by a power of `n`, and `u` is *locally unipotent* when `u - 1` is locally nilpotent; these
are written out as `∀ v, ∃ k, (n ^ k) v = 0`. Semisimplicity is Mathlib's
`Module.End.IsSemisimple`, which makes sense in any dimension: a semisimple endomorphism of a
vector space is automatically locally finite, and a locally finite endomorphism is semisimple
exactly when it is semisimple on every finite-dimensional stable subspace.

The two parts are built by gluing the finite-dimensional decompositions. On a finite-dimensional
stable subspace `W` the semisimple part of `f` is a polynomial in `f`, and the polynomials attached
to two such subspaces define the same map on their intersection. Consequently every `f`-stable
subspace is stable under both parts, and on a finite-dimensional stable subspace the parts restrict
to the Jordan–Chevalley parts of the restriction of `f`.

## Main results

* `Module.End.IsSemisimple.isLocallyFinite`,
  `Module.End.isSemisimple_iff_isLocallyFinite_and_isFinitelySemisimple`: over a field, the
  semisimple endomorphisms are the locally finite endomorphisms that are semisimple on every
  finite-dimensional stable subspace.
* `Module.End.IsLocallyFinite.exists_locallyNilpotent_isSemisimple`,
  `Module.End.locallyNilpotent_isSemisimple_unique`: existence and uniqueness of the additive
  decomposition of a locally finite endomorphism over a perfect field.
* `Module.End.IsSemisimple.mem_invtSubmodule_of_mem_add`,
  `Module.End.mem_invtSubmodule_of_mem_add_isSemisimple`: every subspace stable under `n + s` is
  stable under `s` and under `n`.
* `LinearMap.GeneralLinearGroup.exists_isSemisimple_locallyUnipotent`,
  `LinearMap.GeneralLinearGroup.isSemisimple_locallyUnipotent_unique`: existence and uniqueness of
  the multiplicative decomposition of a locally finite automorphism over a perfect field.
* `LinearMap.GeneralLinearGroup.coe_semisimplePart_apply_of_eq_mul`,
  `LinearMap.GeneralLinearGroup.coe_unipotentPart_apply_of_eq_mul`: on a finite-dimensional stable
  subspace, the two factors restrict to the multiplicative Jordan–Chevalley parts of the
  restricted automorphism.

## References

* J. S. Milne, *Algebraic Groups* (2017), Theorem 9.17 and the discussion preceding it.
* A. Borel, *Linear Algebraic Groups* (1991), §4.3.
* `Mathlib.LinearAlgebra.JordanChevalley`, whose finite-dimensional existence and uniqueness
  theorems are glued here.
-/

public section

open Polynomial

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {f : End K V}

/-! ### Semisimple endomorphisms are locally finite -/

/-- An endomorphism of a vector space is locally finite as soon as every vector is killed by a
nonzero polynomial in it: the orbit of a vector killed by `p(f)` is spanned by its first
`natDegree p` vectors. -/
theorem isLocallyFinite_bot_of_forall_exists_aeval_apply_eq_zero
    (h : ∀ v : V, ∃ p : K[X], p ≠ 0 ∧ aeval f p v = 0) : f.IsLocallyFinite ⊥ := by
  refine isLocallyFinite_iff.2 fun _ v ↦ ?_
  obtain ⟨p, hp, hpv⟩ := h v
  have hfg : (degreeLT K p.natDegree).FG := by
    classical
    rw [degreeLT_eq_span_X_pow]
    exact Submodule.fg_span (Finset.finite_toSet _)
  refine ⟨(degreeLT K p.natDegree).map (LinearMap.applyₗ v ∘ₗ (aeval f).toLinearMap),
    hfg.map _, fun k ↦ Submodule.mem_sup_left ⟨X ^ k % p, ?_, ?_⟩⟩
  · rw [SetLike.mem_coe, mem_degreeLT]
    exact (degree_mod_lt _ hp).trans_le degree_le_natDegree
  · have hk : aeval f (X ^ k : K[X]) v =
        aeval f (X ^ k % p) v + aeval f (X ^ k / p) (aeval f p v) := by
      rw [← mul_apply_eq_comp, ← map_mul, ← LinearMap.add_apply, ← map_add, mul_comm,
        EuclideanDomain.mod_add_div]
    simpa [hpv] using hk.symm

/-- A semisimple endomorphism of a vector space is locally finite. -/
theorem IsSemisimple.isLocallyFinite (hf : f.IsSemisimple) : f.IsLocallyFinite ⊥ := by
  refine isLocallyFinite_bot_of_forall_exists_aeval_apply_eq_zero fun v ↦ ?_
  let ψ : K[X] →ₗ[K] V := LinearMap.applyₗ v ∘ₗ (aeval f).toLinearMap
  have hψ (q : K[X]) : ψ q = aeval f q v := rfl
  have hψX (q : K[X]) : ψ (X * q) = f (ψ q) := by rw [hψ, hψ, map_mul, aeval_X, mul_apply_eq_comp]
  -- The image under `f` of the span of the orbit of `v` is stable, so it has a stable
  -- complement `C`; the component `c` of `v` in `C` is a polynomial in `f` applied to `v`, and
  -- `f c` lies in both summands.
  have hstable : (LinearMap.range ψ).map f ∈ f.invtSubmodule := by
    rw [mem_invtSubmodule]
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨ψ (X * q), ⟨_, rfl⟩, by rw [hψX]⟩
  obtain ⟨C, hC, hcompl⟩ := isSemisimple_iff.1 hf _ hstable
  obtain ⟨_, c, ⟨_, ⟨a, rfl⟩, rfl⟩, hc, hv⟩ :=
    Submodule.codisjoint_iff_exists_add_eq.1 hcompl.codisjoint v
  have hc' : c = ψ (1 - X * a) := by
    rw [map_sub, hψX, hψ 1, map_one, one_apply_eq_self]
    exact eq_sub_of_add_eq' hv
  have hfc : f c = 0 := Submodule.disjoint_def.1 hcompl.disjoint _
    ⟨c, ⟨_, hc'.symm⟩, rfl⟩ ((mem_invtSubmodule f).1 hC hc)
  refine ⟨X * (1 - X * a), fun h0 ↦ ?_, ?_⟩
  · have h1 : (1 - X * a : K[X]) = 0 := (mul_eq_zero.1 h0).resolve_left X_ne_zero
    simpa using congrArg (eval 0) h1
  · rw [← hψ, hψX, ← hc', hfc]

end Module.End

namespace Module.End

variable {R M : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
  {f : End R M}

/-- Over a noetherian ring, a locally finite endomorphism which is semisimple on every finitely
generated stable submodule is semisimple. -/
theorem IsFinitelySemisimple.isSemisimple_of_isLocallyFinite (hf : f.IsFinitelySemisimple)
    (hfin : f.IsLocallyFinite ⊥) : f.IsSemisimple :=
  isSemisimple_of_forall_exists_isSemisimple_restrict fun v ↦ by
    obtain ⟨W, hW, hWfg, hv⟩ := isLocallyFinite_bot_iff.1 hfin v
    exact ⟨W, hW, hv, hf W hW (Module.Finite.iff_fg.2 hWfg)⟩

end Module.End

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {f : End K V}

/-- An endomorphism of a vector space is semisimple exactly when it is locally finite and
semisimple on every finite-dimensional stable subspace. -/
theorem isSemisimple_iff_isLocallyFinite_and_isFinitelySemisimple :
    f.IsSemisimple ↔ f.IsLocallyFinite ⊥ ∧ f.IsFinitelySemisimple :=
  ⟨fun hf ↦ ⟨hf.isLocallyFinite, hf.isFinitelySemisimple⟩,
    fun h ↦ h.2.isSemisimple_of_isLocallyFinite h.1⟩

/-! ### Polynomials computing the semisimple part on a stable subspace -/

/-- The polynomial `p` computes the semisimple part of `f` on the subspace `W`: on `W`, the
endomorphism `p(f)` is killed by a squarefree polynomial and `f - p(f)` is nilpotent. -/
private def IsJordanPolynomialOn (f : End K V) (W : Submodule K V) (p : K[X]) : Prop :=
  (∃ q : K[X], Squarefree q ∧ ∀ w ∈ W, aeval f (q.comp p) w = 0) ∧
    ∃ k : ℕ, ∀ w ∈ W, aeval f ((X - p) ^ k) w = 0

private theorem IsJordanPolynomialOn.mono {W W' : Submodule K V} {p : K[X]}
    (h : IsJordanPolynomialOn f W p) (hle : W' ≤ W) : IsJordanPolynomialOn f W' p :=
  ⟨h.1.imp fun _ hq ↦ ⟨hq.1, fun w hw ↦ hq.2 w (hle hw)⟩,
    h.2.imp fun _ hk w hw ↦ hk w (hle hw)⟩

/-- On a stable subspace, a Jordan polynomial evaluates to a semisimple endomorphism. -/
private theorem IsJordanPolynomialOn.isSemisimple_restrict {W : Submodule K V} {p : K[X]}
    (h : IsJordanPolynomialOn f W p) (hW : ∀ x ∈ W, f x ∈ W) :
    IsSemisimple (aeval (f.restrict hW) p) := by
  obtain ⟨q, hq, hqW⟩ := h.1
  refine isSemisimple_of_squarefree_aeval_eq_zero hq (LinearMap.ext fun w ↦ Subtype.ext ?_)
  rw [← aeval_comp, coe_aeval_restrict_apply, hqW w w.property, LinearMap.zero_apply,
    Submodule.coe_zero]

/-- On a stable subspace, a Jordan polynomial differs from `f` by a nilpotent endomorphism. -/
private theorem IsJordanPolynomialOn.isNilpotent_restrict {W : Submodule K V} {p : K[X]}
    (h : IsJordanPolynomialOn f W p) (hW : ∀ x ∈ W, f x ∈ W) :
    IsNilpotent (f.restrict hW - aeval (f.restrict hW) p) := by
  obtain ⟨k, hk⟩ := h.2
  refine ⟨k, LinearMap.ext fun w ↦ Subtype.ext ?_⟩
  have hX : f.restrict hW - aeval (f.restrict hW) p = aeval (f.restrict hW) (X - p) := by
    rw [map_sub, aeval_X]
  rw [hX, ← map_pow, coe_aeval_restrict_apply, hk w w.property, LinearMap.zero_apply,
    Submodule.coe_zero]

/-- Every finite-dimensional stable subspace has a Jordan polynomial, by the finite-dimensional
Jordan–Chevalley decomposition. -/
private theorem exists_isJordanPolynomialOn [PerfectField K] {W : Submodule K V}
    (hW : ∀ x ∈ W, f x ∈ W) [FiniteDimensional K W] : ∃ p, IsJordanPolynomialOn f W p := by
  obtain ⟨n, -, s, hs, ⟨k, hk⟩, hss, hfs⟩ :=
    Module.End.exists_isNilpotent_isSemisimple (f := f.restrict hW)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hs
  obtain ⟨p, rfl⟩ := hs
  have hn : n = aeval (f.restrict hW) (X - p) := by
    rw [map_sub, aeval_X]
    exact eq_sub_of_add_eq hfs.symm
  refine ⟨p, ⟨minpoly K (aeval (f.restrict hW) p), hss.minpoly_squarefree, fun w hw ↦ ?_⟩,
    k, fun w hw ↦ ?_⟩
  · rw [← coe_aeval_restrict_apply f hW _ ⟨w, hw⟩, aeval_comp, minpoly.aeval,
      LinearMap.zero_apply, Submodule.coe_zero]
  · rw [← coe_aeval_restrict_apply f hW _ ⟨w, hw⟩, map_pow, ← hn, hk, LinearMap.zero_apply,
      Submodule.coe_zero]

/-- On a finite-dimensional stable subspace, the semisimple part of any Jordan–Chevalley
decomposition of the restriction of `f` is the value of a Jordan polynomial. -/
private theorem IsJordanPolynomialOn.eq_aeval_restrict [PerfectField K] {W : Submodule K V}
    {p : K[X]} (h : IsJordanPolynomialOn f W p) (hW : ∀ x ∈ W, f x ∈ W) [FiniteDimensional K W]
    {n s : End K W} (hn : IsNilpotent n) (hs : s.IsSemisimple) (hc : Commute n s)
    (hns : n + s = f.restrict hW) : s = aeval (f.restrict hW) p := by
  have hXp := (Commute.all (X - p) p).map (aeval (f.restrict hW))
  rw [map_sub, aeval_X] at hXp
  exact (isNilpotent_isSemisimple_unique hn hs (h.isNilpotent_restrict hW)
    (h.isSemisimple_restrict hW) hc hXp (by rw [hns, sub_add_cancel])).2

/-- Two Jordan polynomials define the same endomorphism at every common vector of their
subspaces, by uniqueness of the finite-dimensional Jordan–Chevalley decomposition. -/
private theorem IsJordanPolynomialOn.aeval_apply_eq [PerfectField K] {W W' : Submodule K V}
    {p p' : K[X]} (h : IsJordanPolynomialOn f W p) (h' : IsJordanPolynomialOn f W' p')
    (hW : ∀ x ∈ W, f x ∈ W) (hW' : ∀ x ∈ W', f x ∈ W') [FiniteDimensional K W]
    {v : V} (hv : v ∈ W) (hv' : v ∈ W') : aeval f p v = aeval f p' v := by
  have hU : ∀ x ∈ W ⊓ W', f x ∈ W ⊓ W' := fun x hx ↦
    Submodule.mem_inf.2 ⟨hW x (Submodule.mem_inf.1 hx).1, hW' x (Submodule.mem_inf.1 hx).2⟩
  have : FiniteDimensional K ↥(W ⊓ W') := Submodule.finiteDimensional_of_le inf_le_left
  have h₁ := h.mono (inf_le_left : W ⊓ W' ≤ W)
  have h₂ := h'.mono (inf_le_right : W ⊓ W' ≤ W')
  have hXp := (Commute.all (X - p) p).map (aeval (f.restrict hU))
  rw [map_sub, aeval_X] at hXp
  have key := h₂.eq_aeval_restrict hU (h₁.isNilpotent_restrict hU) (h₁.isSemisimple_restrict hU)
    hXp (sub_add_cancel _ _)
  simpa using congrArg (fun g : End K ↥(W ⊓ W') ↦ (g ⟨v, Submodule.mem_inf.2 ⟨hv, hv'⟩⟩ : V)) key

/-- Every finitely generated subspace lies in a finite-dimensional stable subspace carrying a
Jordan polynomial. -/
private theorem IsLocallyFinite.exists_isJordanPolynomialOn [PerfectField K]
    (hf : f.IsLocallyFinite ⊥) {N : Submodule K V} (hN : N.FG) :
    ∃ (W : Submodule K V) (p : K[X]),
      (∀ x ∈ W, f x ∈ W) ∧ W.FG ∧ N ≤ W ∧ IsJordanPolynomialOn f W p := by
  obtain ⟨W, hW, hWfg, hNW⟩ := hf.exists_fg_mem_invtSubmodule hN
  have hW' := (mem_invtSubmodule_iff_forall_mem_of_mem f).1 hW
  have : FiniteDimensional K W := Module.Finite.iff_fg.2 hWfg
  obtain ⟨p, hp⟩ := Module.End.exists_isJordanPolynomialOn hW'
  exact ⟨W, p, hW', hWfg, hNW, hp⟩

/-- The endomorphism `s` is computed by the Jordan polynomial of `f` on every finite-dimensional
`f`-stable subspace. This characterises the semisimple part of a locally finite `f`. -/
private def IsGluedSemisimplePart (f s : End K V) : Prop :=
  ∀ (W : Submodule K V) (p : K[X]), (∀ x ∈ W, f x ∈ W) → W.FG → IsJordanPolynomialOn f W p →
    ∀ w ∈ W, s w = aeval f p w

/-- The Jordan polynomials of the finite-dimensional stable subspaces glue to an endomorphism. -/
private theorem IsLocallyFinite.exists_isGluedSemisimplePart [PerfectField K]
    (hf : f.IsLocallyFinite ⊥) : ∃ s : End K V, IsGluedSemisimplePart f s := by
  choose W P hW hWfg hvW hP using
    fun v : V ↦ hf.exists_isJordanPolynomialOn (Submodule.fg_span_singleton v)
  have hmem (v : V) : v ∈ W v := hvW v (Submodule.mem_span_singleton_self v)
  -- The value chosen at a vector agrees with every Jordan polynomial around that vector.
  have key (U : Submodule K V) (p : K[X]) (hU : ∀ x ∈ U, f x ∈ U) (hUfg : U.FG)
      (hp : IsJordanPolynomialOn f U p) (w : V) (hw : w ∈ U) :
      aeval f (P w) w = aeval f p w :=
    have : FiniteDimensional K U := Module.Finite.iff_fg.2 hUfg
    (hp.aeval_apply_eq (hP w) hU (hW w) hw (hmem w)).symm
  refine ⟨{ toFun := fun v ↦ aeval f (P v) v, map_add' := fun x y ↦ ?_,
            map_smul' := fun c x ↦ ?_ }, fun U p hU hUfg hp w hw ↦ key U p hU hUfg hp w hw⟩
  · -- Compare the three values on a common finite-dimensional stable subspace.
    have hU : ∀ z ∈ W x ⊔ W y, f z ∈ W x ⊔ W y := fun z hz ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
      rw [map_add]
      exact add_mem (Submodule.mem_sup_left (hW x a ha)) (Submodule.mem_sup_right (hW y b hb))
    have hUfg : (W x ⊔ W y).FG := (hWfg x).sup (hWfg y)
    have : FiniteDimensional K ↥(W x ⊔ W y) := Module.Finite.iff_fg.2 hUfg
    obtain ⟨p, hp⟩ := Module.End.exists_isJordanPolynomialOn hU
    have hx : x ∈ W x ⊔ W y := Submodule.mem_sup_left (hmem x)
    have hy : y ∈ W x ⊔ W y := Submodule.mem_sup_right (hmem y)
    rw [key _ p hU hUfg hp x hx, key _ p hU hUfg hp y hy,
      key _ p hU hUfg hp (x + y) (add_mem hx hy), map_add]
  · rw [key _ (P x) (hW x) (hWfg x) (hP x) (c • x) ((W x).smul_mem c (hmem x)), map_smul,
      RingHom.id_apply]

variable [PerfectField K] {s : End K V}

/-- A glued semisimple part is, around every finitely generated subspace, the value of a Jordan
polynomial on a finite-dimensional stable subspace. -/
private theorem IsGluedSemisimplePart.exists_aeval_apply_eq (hs : IsGluedSemisimplePart f s)
    (hf : f.IsLocallyFinite ⊥) {N : Submodule K V} (hN : N.FG) :
    ∃ (W : Submodule K V) (p : K[X]), (∀ x ∈ W, f x ∈ W) ∧ N ≤ W ∧
      IsJordanPolynomialOn f W p ∧ ∀ w ∈ W, s w = aeval f p w := by
  obtain ⟨W, p, hW, hWfg, hNW, hp⟩ := hf.exists_isJordanPolynomialOn hN
  exact ⟨W, p, hW, hNW, hp, hs W p hW hWfg hp⟩

/-- A glued semisimple part preserves every `f`-stable subspace. -/
private theorem IsGluedSemisimplePart.apply_mem (hs : IsGluedSemisimplePart f s)
    (hf : f.IsLocallyFinite ⊥) {U : Submodule K V} (hU : ∀ x ∈ U, f x ∈ U) {u : V}
    (hu : u ∈ U) : s u ∈ U := by
  obtain ⟨W, p, -, hNW, -, hsW⟩ := hs.exists_aeval_apply_eq hf (Submodule.fg_span_singleton u)
  rw [hsW u (hNW (Submodule.mem_span_singleton_self u))]
  exact aeval_apply_smul_mem_of_le_comap hu p f hU

/-- A glued semisimple part commutes with `f`. -/
private theorem IsGluedSemisimplePart.commute (hs : IsGluedSemisimplePart f s)
    (hf : f.IsLocallyFinite ⊥) : Commute f s := LinearMap.ext fun v ↦ by
  obtain ⟨W, p, hW, hNW, -, hsW⟩ := hs.exists_aeval_apply_eq hf (Submodule.fg_span_singleton v)
  have hv : v ∈ W := hNW (Submodule.mem_span_singleton_self v)
  have hXp := (Commute.all X p).map (aeval f)
  rw [aeval_X] at hXp
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hsW v hv, hsW (f v) (hW v hv),
    ← mul_apply_eq_comp, ← mul_apply_eq_comp, hXp.eq]

/-- A glued semisimple part is semisimple: it is semisimple on the finite-dimensional
`f`-stable subspaces, which cover the space. -/
private theorem IsGluedSemisimplePart.isSemisimple (hs : IsGluedSemisimplePart f s)
    (hf : f.IsLocallyFinite ⊥) : s.IsSemisimple :=
  isSemisimple_of_forall_exists_isSemisimple_restrict fun v ↦ by
    obtain ⟨W, p, hW, hNW, hp, hsW⟩ :=
      hs.exists_aeval_apply_eq hf (Submodule.fg_span_singleton v)
    have hWs : ∀ x ∈ W, s x ∈ W := fun x hx ↦ hs.apply_mem hf hW hx
    have hres : s.restrict hWs = aeval (f.restrict hW) p := LinearMap.ext fun w ↦
      Subtype.ext (by rw [coe_aeval_restrict_apply, LinearMap.coe_restrict_apply, hsW w w.property])
    refine ⟨W, (mem_invtSubmodule_iff_forall_mem_of_mem s).2 hWs,
      hNW (Submodule.mem_span_singleton_self v), ?_⟩
    exact hres ▸ hp.isSemisimple_restrict hW

/-- The difference of `f` and a glued semisimple part is locally nilpotent. -/
private theorem IsGluedSemisimplePart.exists_pow_sub_apply_eq_zero
    (hs : IsGluedSemisimplePart f s) (hf : f.IsLocallyFinite ⊥) (v : V) :
    ∃ k : ℕ, ((f - s) ^ k) v = 0 := by
  obtain ⟨W, p, hW, hNW, hp, hsW⟩ := hs.exists_aeval_apply_eq hf (Submodule.fg_span_singleton v)
  have hv : v ∈ W := hNW (Submodule.mem_span_singleton_self v)
  obtain ⟨k, hk⟩ := hp.2
  -- On `W` the powers of `f - s` are the powers of the polynomial `X - p` in `f`.
  have hpow (j : ℕ) : ∀ w ∈ W, ((f - s) ^ j) w = aeval f ((X - p) ^ j) w := by
    induction j with
    | zero => intro w _; simp
    | succ j ih =>
      intro w hw
      have h1 : (f - s) w = aeval f (X - p) w := by
        rw [map_sub, aeval_X, LinearMap.sub_apply, LinearMap.sub_apply, hsW w hw]
      rw [pow_succ, mul_apply_eq_comp, h1,
        ih _ (aeval_apply_smul_mem_of_le_comap hw _ f hW), ← mul_apply_eq_comp, ← map_mul,
        ← pow_succ]
  exact ⟨k, by rw [hpow k v hv, hk v hv]⟩

/-! ### The additive decomposition -/

/-- **Jordan–Chevalley decomposition of a locally finite endomorphism.** Over a perfect field, a
locally finite endomorphism of a vector space, not necessarily finite-dimensional, is the sum of a
locally nilpotent endomorphism and a semisimple endomorphism which commute. -/
theorem IsLocallyFinite.exists_locallyNilpotent_isSemisimple (hf : f.IsLocallyFinite ⊥) :
    ∃ n s : End K V, (∀ v, ∃ k : ℕ, (n ^ k) v = 0) ∧ s.IsSemisimple ∧ Commute n s ∧ f = n + s := by
  obtain ⟨s, hs⟩ := hf.exists_isGluedSemisimplePart
  exact ⟨f - s, s, hs.exists_pow_sub_apply_eq_zero hf, hs.isSemisimple hf,
    (hs.commute hf).sub_left (Commute.refl s), (sub_add_cancel f s).symm⟩

omit [PerfectField K] in
/-- The sum of a locally nilpotent endomorphism and a semisimple endomorphism which commute is
locally finite. -/
theorem isLocallyFinite_add_of_locallyNilpotent_of_isSemisimple {n s : End K V}
    (hn : ∀ v, ∃ k : ℕ, (n ^ k) v = 0) (hs : s.IsSemisimple) (hc : Commute n s) :
    (n + s).IsLocallyFinite ⊥ :=
  isLocallyFinite_bot_iff.2 fun v ↦ by
    obtain ⟨P, hPn, hPs, hP, hv⟩ := IsLocallyFinite.exists_fg_mem_invtSubmodule_of_commute hc
      (isLocallyFinite_of_forall_exists_pow_apply_eq_zero hn) hs.isLocallyFinite
      (Submodule.fg_span_singleton v)
    exact ⟨P, (mem_invtSubmodule _).2 fun x hx ↦
      add_mem ((mem_invtSubmodule n).1 hPn hx) ((mem_invtSubmodule s).1 hPs hx), hP,
      hv (Submodule.mem_span_singleton_self v)⟩

/-- The semisimple summand of any decomposition into commuting locally nilpotent and semisimple
endomorphisms is computed by the Jordan polynomials of the sum. -/
private theorem isGluedSemisimplePart_of_add {n s : End K V}
    (hn : ∀ v, ∃ k : ℕ, (n ^ k) v = 0) (hs : s.IsSemisimple) (hc : Commute n s) :
    IsGluedSemisimplePart (n + s) s := by
  intro W p hW hWfg hp w hw
  -- Enlarge `W` to a finite-dimensional subspace `U` stable under both `n` and `s`.
  obtain ⟨U, hUn, hUs, hUfg, hWU⟩ := IsLocallyFinite.exists_fg_mem_invtSubmodule_of_commute hc
    (isLocallyFinite_of_forall_exists_pow_apply_eq_zero hn) hs.isLocallyFinite hWfg
  have hUn' := (mem_invtSubmodule_iff_forall_mem_of_mem n).1 hUn
  have hUs' := (mem_invtSubmodule_iff_forall_mem_of_mem s).1 hUs
  have hU : ∀ x ∈ U, (n + s) x ∈ U := fun x hx ↦ add_mem (hUn' x hx) (hUs' x hx)
  have : FiniteDimensional K U := Module.Finite.iff_fg.2 hUfg
  obtain ⟨p', hp'⟩ := Module.End.exists_isJordanPolynomialOn hU
  -- On `U` the restrictions of `n` and `s` are a finite-dimensional Jordan–Chevalley
  -- decomposition, so `s` is the Jordan polynomial `p'` there.
  have hss : IsSemisimple (s.restrict hUs') := hs.restrict hUs
  have key := hp'.eq_aeval_restrict hU
    (isNilpotent_restrict_of_forall_exists_pow_apply_eq_zero hn hUn') hss
    (LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun hc.eq x)) (LinearMap.ext fun _ ↦ rfl)
  have hsw : s w = aeval (n + s) p' w := by
    simpa using congrArg (fun g : End K U ↦ (g ⟨w, hWU hw⟩ : V)) key
  rw [hsw]
  exact hp'.aeval_apply_eq hp hU hW (hWU hw) hw

/-- **Uniqueness of the Jordan–Chevalley decomposition of a locally finite endomorphism.** If
`n₁ + s₁ = n₂ + s₂` with `nᵢ` locally nilpotent, `sᵢ` semisimple, and `nᵢ`, `sᵢ` commuting, then
`n₁ = n₂` and `s₁ = s₂`. -/
theorem locallyNilpotent_isSemisimple_unique {n₁ s₁ n₂ s₂ : End K V}
    (hn₁ : ∀ v, ∃ k : ℕ, (n₁ ^ k) v = 0) (hs₁ : s₁.IsSemisimple)
    (hn₂ : ∀ v, ∃ k : ℕ, (n₂ ^ k) v = 0) (hs₂ : s₂.IsSemisimple)
    (hc₁ : Commute n₁ s₁) (hc₂ : Commute n₂ s₂) (h : n₁ + s₁ = n₂ + s₂) :
    n₁ = n₂ ∧ s₁ = s₂ := by
  have hf := isLocallyFinite_add_of_locallyNilpotent_of_isSemisimple hn₁ hs₁ hc₁
  have g₁ := isGluedSemisimplePart_of_add hn₁ hs₁ hc₁
  have g₂ := isGluedSemisimplePart_of_add hn₂ hs₂ hc₂
  rw [← h] at g₂
  have hs : s₁ = s₂ := LinearMap.ext fun v ↦ by
    obtain ⟨W, p, hW, hWfg, hNW, hp⟩ :=
      hf.exists_isJordanPolynomialOn (Submodule.fg_span_singleton v)
    have hv : v ∈ W := hNW (Submodule.mem_span_singleton_self v)
    rw [g₁ W p hW hWfg hp v hv, g₂ W p hW hWfg hp v hv]
  subst hs
  exact ⟨add_right_cancel h, rfl⟩

/-- A subspace stable under the sum of a locally nilpotent endomorphism `n` and a semisimple
endomorphism `s` which commute is stable under `s`. -/
theorem IsSemisimple.mem_invtSubmodule_of_mem_add {n s : End K V} (hs : s.IsSemisimple)
    (hn : ∀ v, ∃ k : ℕ, (n ^ k) v = 0) (hc : Commute n s) {W : Submodule K V}
    (hW : W ∈ (n + s).invtSubmodule) : W ∈ s.invtSubmodule :=
  (mem_invtSubmodule_iff_forall_mem_of_mem s).2 fun _ hx ↦
    (isGluedSemisimplePart_of_add hn hs hc).apply_mem
      (isLocallyFinite_add_of_locallyNilpotent_of_isSemisimple hn hs hc)
      ((mem_invtSubmodule_iff_forall_mem_of_mem _).1 hW) hx

/-- A subspace stable under the sum of a locally nilpotent endomorphism `n` and a semisimple
endomorphism `s` which commute is stable under `n`. -/
theorem mem_invtSubmodule_of_mem_add_isSemisimple {n s : End K V}
    (hn : ∀ v, ∃ k : ℕ, (n ^ k) v = 0) (hs : s.IsSemisimple) (hc : Commute n s)
    {W : Submodule K V} (hW : W ∈ (n + s).invtSubmodule) : W ∈ n.invtSubmodule :=
  (mem_invtSubmodule_iff_forall_mem_of_mem n).2 fun x hx ↦ by
    have hsx := (mem_invtSubmodule_iff_forall_mem_of_mem s).1
      (hs.mem_invtSubmodule_of_mem_add hn hc hW) x hx
    simpa using sub_mem ((mem_invtSubmodule_iff_forall_mem_of_mem _).1 hW x hx) hsx

end Module.End

namespace LinearMap.GeneralLinearGroup

open Module Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-! ### The multiplicative decomposition -/

/-- For commuting automorphisms `s` and `u` with `u` locally unipotent, the product `s * u` is
the sum of `s` and the locally nilpotent endomorphism `s * (u - 1)`, which commutes with `s`. -/
private theorem additive_decomposition_of_mul {s u : GeneralLinearGroup K V}
    (hu : ∀ v, ∃ k : ℕ, (((u : End K V) - 1) ^ k) v = 0) (hc : Commute s u) :
    (∀ v, ∃ k : ℕ, (((s : End K V) * ((u : End K V) - 1)) ^ k) v = 0) ∧
      Commute ((s : End K V) * ((u : End K V) - 1)) (s : End K V) ∧
      (s : End K V) * ((u : End K V) - 1) + (s : End K V) = ((s * u : GeneralLinearGroup K V) :
        End K V) := by
  have hsu : Commute (s : End K V) ((u : End K V) - 1) :=
    hc.units_val.sub_right (Commute.one_right _)
  exact ⟨exists_pow_mul_apply_eq_zero_of_commute hsu hu, (Commute.refl _).mul_left hsu.symm,
    by rw [mul_sub, mul_one, sub_add_cancel, Units.val_mul]⟩

variable [PerfectField K]

/-- **Multiplicative Jordan–Chevalley decomposition of a locally finite automorphism.** Over a
perfect field, a locally finite automorphism of a vector space, not necessarily
finite-dimensional, is the product of a semisimple automorphism and a locally unipotent
automorphism which commute. -/
theorem exists_isSemisimple_locallyUnipotent (g : GeneralLinearGroup K V)
    (hg : Module.End.IsLocallyFinite (g : End K V) ⊥) :
    ∃ s u : GeneralLinearGroup K V, IsSemisimple s ∧
      (∀ v, ∃ k : ℕ, (((u : End K V) - 1) ^ k) v = 0) ∧ Commute s u ∧ g = s * u := by
  obtain ⟨n, s₀, hn, hs₀, hc, hgns⟩ := hg.exists_locallyNilpotent_isSemisimple
  have hgn : Commute (g : End K V) n := hgns ▸ (Commute.refl n).add_left hc.symm
  -- The semisimple part `s₀ = g (1 - g⁻¹ n)` is invertible, since `g⁻¹ n` is locally nilpotent.
  have hnil : ∀ v, ∃ k : ℕ, ((-((↑g⁻¹ : End K V) * n)) ^ k) v = 0 := fun v ↦ by
    simpa using exists_pow_mul_apply_eq_zero_of_commute hgn.units_inv_left hn v
  have hs₀g : s₀ = (g : End K V) * (1 + -((↑g⁻¹ : End K V) * n)) := by
    rw [mul_add, mul_one, mul_neg, ← mul_assoc, Units.mul_inv, one_mul, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq' hgns.symm
  obtain ⟨s, rfl⟩ : IsUnit s₀ :=
    hs₀g ▸ g.isUnit.mul (isUnit_one_add_of_forall_exists_pow_apply_eq_zero _ hnil)
  have hsg : Commute s g := Commute.units_of_val (hgns ▸ hc.symm.add_right (Commute.refl _))
  refine ⟨s, s⁻¹ * g, (isSemisimple_def s).2 hs₀, fun v ↦ ?_,
    (Commute.refl s).inv_right.mul_right hsg, (mul_inv_cancel_left s g).symm⟩
  -- The unipotent part is `1 + s⁻¹ n`.
  have hu : ((s⁻¹ * g : GeneralLinearGroup K V) : End K V) - 1 = (↑s⁻¹ : End K V) * n := by
    rw [Units.val_mul, hgns, mul_add, Units.inv_mul, add_sub_cancel_right]
  rw [hu]
  exact exists_pow_mul_apply_eq_zero_of_commute hc.symm.units_inv_left hn v

/-- **Uniqueness of the multiplicative Jordan–Chevalley decomposition of a locally finite
automorphism.** Two commuting factorizations of the same automorphism into a semisimple and a
locally unipotent automorphism have the same factors. -/
theorem isSemisimple_locallyUnipotent_unique {s₁ u₁ s₂ u₂ : GeneralLinearGroup K V}
    (hs₁ : IsSemisimple s₁) (hu₁ : ∀ v, ∃ k : ℕ, (((u₁ : End K V) - 1) ^ k) v = 0)
    (hc₁ : Commute s₁ u₁)
    (hs₂ : IsSemisimple s₂) (hu₂ : ∀ v, ∃ k : ℕ, (((u₂ : End K V) - 1) ^ k) v = 0)
    (hc₂ : Commute s₂ u₂) (h : s₁ * u₁ = s₂ * u₂) : s₁ = s₂ ∧ u₁ = u₂ := by
  obtain ⟨hn₁, hcn₁, hadd₁⟩ := additive_decomposition_of_mul hu₁ hc₁
  obtain ⟨hn₂, hcn₂, hadd₂⟩ := additive_decomposition_of_mul hu₂ hc₂
  have hs : s₁ = s₂ := Units.ext (locallyNilpotent_isSemisimple_unique hn₁
    ((isSemisimple_def s₁).1 hs₁) hn₂ ((isSemisimple_def s₂).1 hs₂) hcn₁ hcn₂
    (by rw [hadd₁, hadd₂, h])).2
  subst hs
  exact ⟨rfl, mul_left_cancel h⟩

/-- **The Jordan–Chevalley decomposition is compatible with finite-dimensional stable
subspaces.** Let `s` and `u` be commuting automorphisms, `s` semisimple and `u` locally
unipotent, and let `gW` be the automorphism induced by `s * u` on a finite-dimensional stable
subspace `W`. Then the semisimple part of `gW` is the restriction of `s`. -/
theorem coe_semisimplePart_apply_of_eq_mul {s u : GeneralLinearGroup K V} (hs : IsSemisimple s)
    (hu : ∀ v, ∃ k : ℕ, (((u : End K V) - 1) ^ k) v = 0) (hc : Commute s u)
    {W : Submodule K V} [FiniteDimensional K W] (gW : GeneralLinearGroup K W)
    (hgW : ∀ w : W, ((gW : End K W) w : V) = ((s * u : GeneralLinearGroup K V) : End K V) w)
    (w : W) : ((semisimplePart gW : End K W) w : V) = (s : End K V) w := by
  obtain ⟨hn, hcn, hadd⟩ := additive_decomposition_of_mul hu hc
  have hs' : Module.End.IsSemisimple (s : End K V) := (isSemisimple_def s).1 hs
  have hW : W ∈ Module.End.invtSubmodule ((s : End K V) * ((u : End K V) - 1) + (s : End K V)) :=
    (mem_invtSubmodule_iff_forall_mem_of_mem _).2 fun x hx ↦ by
      rw [hadd, ← hgW ⟨x, hx⟩]
      exact Submodule.coe_mem _
  have hWs := (mem_invtSubmodule_iff_forall_mem_of_mem _).1
    (hs'.mem_invtSubmodule_of_mem_add hn hcn hW)
  have hWn := (mem_invtSubmodule_iff_forall_mem_of_mem _).1
    (mem_invtSubmodule_of_mem_add_isSemisimple hn hs' hcn hW)
  have hss : Module.End.IsSemisimple ((s : End K V).restrict hWs) :=
    hs'.restrict (hs'.mem_invtSubmodule_of_mem_add hn hcn hW)
  -- The restrictions of `s (u - 1)` and `s` to `W`, and the additive parts of the multiplicative
  -- decomposition of `gW`, are two finite-dimensional Jordan–Chevalley decompositions of `gW`.
  obtain ⟨hn', hcn', hadd'⟩ := additive_decomposition_of_mul
    (fun x ↦ ((isUnipotent_def _).1 (isUnipotent_unipotentPart gW)).exists_pow_apply_eq_zero x)
    (commute_semisimplePart_unipotentPart gW)
  have key := (isNilpotent_isSemisimple_unique
    (isNilpotent_restrict_of_forall_exists_pow_apply_eq_zero hn hWn) hss
    (isNilpotent_iff_of_finite.2 hn') ((isSemisimple_def _).1 (isSemisimple_semisimplePart gW))
    (LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun hcn.eq x)) hcn' <| by
      rw [hadd', semisimplePart_mul_unipotentPart]
      exact LinearMap.ext fun x ↦ Subtype.ext
        ((LinearMap.congr_fun hadd x).trans (hgW x).symm)).2
  exact (congrArg (fun g : End K W ↦ (g w : V)) key).symm

/-- **The Jordan–Chevalley decomposition is compatible with finite-dimensional stable
subspaces.** Let `s` and `u` be commuting automorphisms, `s` semisimple and `u` locally
unipotent, and let `gW` be the automorphism induced by `s * u` on a finite-dimensional stable
subspace `W`. Then the unipotent part of `gW` is the restriction of `u`. -/
theorem coe_unipotentPart_apply_of_eq_mul {s u : GeneralLinearGroup K V} (hs : IsSemisimple s)
    (hu : ∀ v, ∃ k : ℕ, (((u : End K V) - 1) ^ k) v = 0) (hc : Commute s u)
    {W : Submodule K V} [FiniteDimensional K W] (gW : GeneralLinearGroup K W)
    (hgW : ∀ w : W, ((gW : End K W) w : V) = ((s * u : GeneralLinearGroup K V) : End K V) w)
    (w : W) : ((unipotentPart gW : End K W) w : V) = (u : End K V) w := by
  -- Apply `s`, which is injective, to both sides.
  refine ((Module.End.isUnit_iff _).1 s.isUnit).injective ?_
  rw [← coe_semisimplePart_apply_of_eq_mul hs hu hc gW hgW, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, ← Units.val_mul, ← Units.val_mul, semisimplePart_mul_unipotentPart, hgW]

end LinearMap.GeneralLinearGroup
