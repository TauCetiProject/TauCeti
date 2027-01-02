/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Pulling back annihilators

Over a field, pulling back functionals that annihilate a subspace gives exactly the
annihilator of its inverse image. This is the extension-of-functionals statement needed
when a Hom cocycle space is computed using an embedding into an injective module.

Equivalently, every functional on `V` vanishing on the inverse image of `S` is the
pullback of a functional on the quotient `W ⧸ S`. Conversely, over any commutative ring, a
functional factoring through a quotient `V ⧸ U` annihilates `U`
(`Submodule.comp_mkQ_mem_dualAnnihilator`). A functional annihilates a submodule exactly when it
vanishes on a basis of it (`Submodule.mem_dualAnnihilator_iff_forall_basis`). A submodule `L` is
cut out by the functionals vanishing on it as soon as the functionals on `M ⧸ L` separate points
(`Submodule.dualAnnihilator_dualCoannihilator_eq_of_injective_eval`), in particular when `M ⧸ L`
is projective or `L` is a direct summand of a module whose functionals separate points
(`Submodule.dualAnnihilator_dualCoannihilator_eq_of_projective_quotient`,
`Submodule.dualAnnihilator_dualCoannihilator_eq_of_isCompl`).

For complementary submodules `p` and `q`, over any commutative ring, restriction to `p`
identifies the annihilator of `q` with the dual of `p`
(`Submodule.dualAnnihilatorEquivOfIsCompl`); the inverse extends a functional by zero on `q`.
A functional `φ` is `φ ∘ π_p + φ ∘ π_q` for the projections `π_p` and `π_q`
(`Submodule.comp_projection_add_comp_projection`), and `φ ∘ π_p` annihilates `q`
(`Submodule.comp_projection_mem_dualAnnihilator`), so the annihilators of `p` and `q` are
complementary in the dual
(`Submodule.isCompl_dualAnnihilator`), as Mathlib's `Subspace.isCompl_dualAnnihilator` says for
vector spaces.

Over a field, a finite-dimensional subspace of a dual space whose functionals have no common
zero other than `0` is the whole dual (`Submodule.dualCoannihilator_eq_bot_iff`). More generally,
if a space of functionals on `W` separates the points of `W`
(`Submodule.eq_of_forall_apply_eq_of_dualCoannihilator_eq_bot`), then every functional on a
finite-dimensional space `V` is the pullback of one of them along any injective linear map `V → W`
(`Submodule.exists_mem_comp_eq_of_dualCoannihilator_eq_bot`).

The dual map `f^* : N^* → M^*` of a linear map `f : M → N` exchanges kernel and cokernel up to
duality. Over any commutative ring, `ker f^*` is the space of functionals vanishing on `range f`,
which is `(coker f)^*` (`LinearMap.kerDualMapEquiv`). Over a field, `coker f^* = M^* ⧸ range f^*`
is `(ker f)^*` by restriction (`LinearMap.cokerDualMapEquiv`). So `ker f^*` is finite-dimensional
when `coker f` is, and `coker f^*` when `ker f` is.

The linear algebra of Lagrange multipliers follows over a field: if `DF` does not map `ker D` onto
its codomain, then some nonzero functional `f` makes `f ∘ DF` a pullback `g ∘ D`
(`LinearMap.exists_ne_zero_comp_eq_comp_of_map_ker_ne_top`).
-/

public section

namespace Submodule

/-- A functional factoring through the quotient `V ⧸ U` annihilates `U`. -/
theorem comp_mkQ_mem_dualAnnihilator {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (U : Submodule R V) (ψ : Module.Dual R (V ⧸ U)) : ψ ∘ₗ U.mkQ ∈ U.dualAnnihilator := by
  rw [← U.range_dualMap_mkQ_eq, ← LinearMap.dualMap_apply']
  exact LinearMap.mem_range_self _ ψ

/-- A submodule `L` is cut out by the functionals vanishing on it when the functionals on
`M ⧸ L` separate its points. -/
theorem dualAnnihilator_dualCoannihilator_eq_of_injective_eval {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (L : Submodule R M)
    (h : Function.Injective (Module.Dual.eval R (M ⧸ L))) :
    L.dualAnnihilator.dualCoannihilator = L := by
  refine le_antisymm (fun t ht ↦ ?_) L.le_dualAnnihilator_dualCoannihilator
  rw [← Submodule.Quotient.mk_eq_zero]
  refine (injective_iff_map_eq_zero _).1 h _ (LinearMap.ext fun φ ↦ ?_)
  simpa only [Module.Dual.eval_apply, LinearMap.zero_apply, LinearMap.comp_apply, mkQ_apply] using
    (mem_dualCoannihilator t).mp ht _ (L.comp_mkQ_mem_dualAnnihilator φ)

/-- A submodule with projective quotient is cut out by the functionals vanishing on it. -/
theorem dualAnnihilator_dualCoannihilator_eq_of_projective_quotient {R M : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] (L : Submodule R M)
    [Module.Projective R (M ⧸ L)] : L.dualAnnihilator.dualCoannihilator = L :=
  L.dualAnnihilator_dualCoannihilator_eq_of_injective_eval <| (injective_iff_map_eq_zero _).2
    fun x hx ↦ (Module.forall_dual_apply_eq_zero_iff R x).1 fun φ ↦ LinearMap.congr_fun hx φ

/-- A direct summand of a module whose functionals separate points is cut out by the functionals
vanishing on it. -/
theorem dualAnnihilator_dualCoannihilator_eq_of_isCompl {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (hM : Function.Injective (Module.Dual.eval R M))
    {L P : Submodule R M} (h : IsCompl L P) : L.dualAnnihilator.dualCoannihilator = L := by
  -- The functionals on `M ⧸ L ≃ P` separate points, since those on `M` do.
  let e := quotientEquivOfIsCompl L P h
  refine L.dualAnnihilator_dualCoannihilator_eq_of_injective_eval
    ((injective_iff_map_eq_zero _).2 fun x hx ↦ e.map_eq_zero_iff.1 ?_)
  rw [← coe_eq_zero]
  refine (injective_iff_map_eq_zero _).1 hM _ (LinearMap.ext fun g ↦ ?_)
  simpa using LinearMap.congr_fun hx (g ∘ₗ P.subtype ∘ₗ e.toLinearMap)

/-- A space of functionals whose only common zero is `0` separates points. -/
theorem eq_of_forall_apply_eq_of_dualCoannihilator_eq_bot {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {Φ : Submodule R (Module.Dual R M)}
    (hΦ : Φ.dualCoannihilator = ⊥) {v w : M} (h : ∀ φ ∈ Φ, φ v = φ w) : v = w := by
  rw [← sub_eq_zero, ← mem_bot R, ← hΦ, mem_dualCoannihilator]
  exact fun φ hφ ↦ by rw [map_sub, h φ hφ, sub_self]

/-- A functional annihilates a submodule exactly when it vanishes on a basis of it. -/
theorem mem_dualAnnihilator_iff_forall_basis {R M ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {W : Submodule R M} (b : Module.Basis ι R W) (φ : Module.Dual R M) :
    φ ∈ W.dualAnnihilator ↔ ∀ i, φ (b i) = 0 := by
  rw [mem_dualAnnihilator]
  refine ⟨fun h i ↦ h _ (b i).property, fun h w hw ↦ ?_⟩
  exact LinearMap.congr_fun (b.ext (f₁ := φ ∘ₗ W.subtype) (f₂ := 0) h) ⟨w, hw⟩

section IsCompl

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (p q : Submodule R V)

/-- For complementary submodules `p` and `q`, restriction to `p` identifies the functionals
annihilating `q` with the functionals on `p`. The inverse extends a functional on `p` by zero
on `q`. -/
noncomputable def dualAnnihilatorEquivOfIsCompl (h : IsCompl p q) :
    q.dualAnnihilator ≃ₗ[R] Module.Dual R p :=
  q.dualQuotEquivDualAnnihilator.symm ≪≫ₗ (q.quotientEquivOfIsCompl p h.symm).symm.dualMap

/-- The identification of `q.dualAnnihilator` with `Module.Dual R p` restricts a functional
to `p`. -/
@[simp]
theorem dualAnnihilatorEquivOfIsCompl_apply (h : IsCompl p q) (φ : q.dualAnnihilator) (x : p) :
    dualAnnihilatorEquivOfIsCompl p q h φ x = (φ : Module.Dual R V) x := by
  -- The inverse of the quotient map sends `x ∈ p` back to its class in `V ⧸ q`.
  have hx : (q.quotientEquivOfIsCompl p h.symm).symm x = Quotient.mk (x : V) :=
    (LinearEquiv.symm_apply_eq _).2 (quotientEquivOfIsCompl_apply_mk_right h.symm x).symm
  rw [dualAnnihilatorEquivOfIsCompl, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply, hx,
    dualQuotEquivDualAnnihilator_symm_apply_mk]
  -- Mathlib's `FunLike` instance on `q.dualAnnihilator` is defined by `coe φ := φ.val` and has
  -- no evaluation lemma, so the remaining coercion step holds by that field.
  rfl

/-- The inverse of `Submodule.dualAnnihilatorEquivOfIsCompl` extends a functional on `p` by
zero on `q`. -/
@[simp]
theorem coe_dualAnnihilatorEquivOfIsCompl_symm_apply (h : IsCompl p q) (ψ : Module.Dual R p) :
    ((dualAnnihilatorEquivOfIsCompl p q h).symm ψ : Module.Dual R V) = LinearMap.ofIsCompl h ψ 0 :=
  (LinearMap.ofIsCompl_eq h
    (fun x ↦ by rw [← dualAnnihilatorEquivOfIsCompl_apply p q h, LinearEquiv.apply_symm_apply])
    fun x ↦
      ((mem_dualAnnihilator _).1 ((dualAnnihilatorEquivOfIsCompl p q h).symm ψ).property x
          x.property).symm).symm

/-- A linear map is the sum of its composites with the projections onto complementary
submodules `p` and `q`. -/
theorem comp_projection_add_comp_projection {W : Type*} [AddCommGroup W] [Module R W]
    (h : IsCompl p q) (f : V →ₗ[R] W) :
    f ∘ₗ p.projection q h + f ∘ₗ q.projection p h.symm = f := by
  rw [← LinearMap.comp_add, projection_add_projection_eq_id, LinearMap.comp_id]

/-- A functional composed with the projection onto `p` along `q` annihilates `q`. -/
theorem comp_projection_mem_dualAnnihilator (h : IsCompl p q) (φ : Module.Dual R V) :
    φ ∘ₗ p.projection q h ∈ q.dualAnnihilator :=
  (mem_dualAnnihilator _).2 fun x hx ↦ by simp [projection_apply_of_mem_right h hx]

/-- Over any commutative ring, the dual annihilators `p^⊥` and `q^⊥` of complementary submodules
`p` and `q` are complementary in the dual. Mathlib's `Subspace.isCompl_dualAnnihilator` is the case
of vector spaces. -/
theorem isCompl_dualAnnihilator (h : IsCompl p q) :
    IsCompl p.dualAnnihilator q.dualAnnihilator := by
  refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (eq_top_iff.2 fun φ _ ↦ ?_)⟩
  · rw [← dualAnnihilator_sup_eq, h.sup_eq_top, dualAnnihilator_top]
  · rw [← comp_projection_add_comp_projection q p h.symm φ]
    exact add_mem_sup (comp_projection_mem_dualAnnihilator q p h.symm φ)
      (comp_projection_mem_dualAnnihilator p q h φ)

end IsCompl

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- Pullback of functionals annihilating `S` gives all functionals annihilating its
inverse image. Neither the map nor either vector space needs to be finite-dimensional. -/
@[simp]
theorem dualAnnihilator_map_dualMap_eq (S : Submodule k W) (f : V →ₗ[k] W) :
    S.dualAnnihilator.map f.dualMap = (S.comap f).dualAnnihilator := by
  rw [← S.range_dualMap_mkQ_eq, ← LinearMap.range_comp, LinearMap.dualMap_comp_dualMap,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.ker_comp, ker_mkQ]

/-- Over a field, the functionals of a finite-dimensional subspace `Φ` of a dual space have no
common zero other than `0` exactly when `Φ` is the whole dual. -/
@[simp]
theorem dualCoannihilator_eq_bot_iff {Φ : Submodule k (Module.Dual k V)}
    [FiniteDimensional k Φ] : Φ.dualCoannihilator = ⊥ ↔ Φ = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ dualCoannihilator_top⟩
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Φ), h, dualAnnihilator_bot]

/-- If the functionals in `Φ` separate the points of `W`, then every functional on a
finite-dimensional space `V` is the pullback of one in `Φ` along a given injective linear map
`T : V → W`. -/
theorem exists_mem_comp_eq_of_dualCoannihilator_eq_bot [FiniteDimensional k V]
    {Φ : Submodule k (Module.Dual k W)} (hΦ : Φ.dualCoannihilator = ⊥) {T : V →ₗ[k] W}
    (hT : Function.Injective T) (φ : Module.Dual k V) : ∃ ψ ∈ Φ, ψ ∘ₗ T = φ := by
  obtain ⟨f, rfl⟩ := LinearMap.dualMap_surjective_of_injective hT φ
  have hsep : ∀ w ∈ T.range, w ≠ 0 → ∃ ψ ∈ (Φ : Set (Module.Dual k W)), ψ w ≠ 0 := by
    intro w _ hw
    by_contra! h
    exact hw (eq_of_forall_apply_eq_of_dualCoannihilator_eq_bot hΦ (by simpa using h))
  obtain ⟨ψ, hψ, he⟩ := f.exists_mem_span_eqOn T.range hsep
  rw [span_eq] at hψ
  exact ⟨ψ, hψ, LinearMap.ext fun v ↦ he (T.mem_range_self v)⟩

end Submodule

namespace LinearMap

open Module

section CommRing

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)

/-- The kernel of the dual map `f^*` is the dual of the cokernel of `f`: a functional on `N`
vanishing on `range f` is a functional on `N ⧸ range f`. -/
noncomputable def kerDualMapEquiv : ker f.dualMap ≃ₗ[R] Dual R (N ⧸ range f) :=
  (LinearEquiv.ofEq _ _ f.ker_dualMap_eq_dualAnnihilator_range).trans
    (range f).dualQuotEquivDualAnnihilator.symm

@[simp]
theorem kerDualMapEquiv_apply_mk (φ : ker f.dualMap) (n : N) :
    f.kerDualMapEquiv φ (Submodule.Quotient.mk n) = (φ : Dual R N) n :=
  (rfl)

@[simp]
theorem coe_kerDualMapEquiv_symm (ψ : Dual R (N ⧸ range f)) :
    (f.kerDualMapEquiv.symm ψ : Dual R N) = ψ ∘ₗ (range f).mkQ :=
  (rfl)

end CommRing

section Field

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] (f : M →ₗ[K] N)

/-- The cokernel of the dual map `f^*` is the dual of the kernel of `f`: the class of a functional
on `M` modulo `range f^*` is its restriction to `ker f`. -/
noncomputable def cokerDualMapEquiv : (Dual K M ⧸ range f.dualMap) ≃ₗ[K] Dual K (ker f) :=
  (Submodule.quotEquivOfEq _ _ f.range_dualMap_eq_dualAnnihilator_ker).trans
    (Subspace.quotAnnihilatorEquiv (ker f))

@[simp]
theorem cokerDualMapEquiv_mk_apply (θ : Dual K M) (u : ker f) :
    f.cokerDualMapEquiv (Submodule.Quotient.mk θ) u = θ u := by
  simp [cokerDualMapEquiv]

/-- The kernel of `f^*` is finite-dimensional when the cokernel of `f` is: it is the dual of the
cokernel (`LinearMap.kerDualMapEquiv`). -/
instance finiteDimensional_ker_dualMap [FiniteDimensional K (N ⧸ range f)] :
    FiniteDimensional K (ker f.dualMap) :=
  Module.Finite.equiv f.kerDualMapEquiv.symm

/-- The cokernel of `f^*` is finite-dimensional when the kernel of `f` is: it is the dual of the
kernel (`LinearMap.cokerDualMapEquiv`). -/
instance finiteDimensional_quotient_range_dualMap [FiniteDimensional K (ker f)] :
    FiniteDimensional K (Dual K M ⧸ range f.dualMap) :=
  Module.Finite.equiv f.cokerDualMapEquiv.symm

/-- The `finrank` of the kernel of `f^*` equals the `finrank` of the cokernel of `f`. When the
cokernel is finite-dimensional this says the two spaces have the same dimension. -/
theorem finrank_ker_dualMap_eq_finrank_quotient_range :
    finrank K (ker f.dualMap) = finrank K (N ⧸ range f) :=
  f.kerDualMapEquiv.finrank_eq.trans Subspace.dual_finrank_eq

/-- The `finrank` of the cokernel of `f^*` equals the `finrank` of the kernel of `f`. When the
kernel is finite-dimensional this says the two spaces have the same dimension. -/
@[simp]
theorem finrank_quotient_range_dualMap :
    finrank K (Dual K M ⧸ range f.dualMap) = finrank K (ker f) :=
  f.cokerDualMapEquiv.finrank_eq.trans Subspace.dual_finrank_eq

end Field

section Lagrange

variable {k V W U : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]

/-- **Lagrange multipliers**, linear-algebra form. If `DF` does not map the kernel of `D` onto its
codomain, then some nonzero functional `f` and some functional `g` satisfy `f ∘ DF = g ∘ D`. -/
theorem exists_ne_zero_comp_eq_comp_of_map_ker_ne_top {D : V →ₗ[k] W} {DF : V →ₗ[k] U}
    (h : (ker D).map DF ≠ ⊤) :
    ∃ f : Module.Dual k U, f ≠ 0 ∧ ∃ g : Module.Dual k W, f ∘ₗ DF = g ∘ₗ D := by
  obtain ⟨f, hf0, hf⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 h) inferInstance
  have hmem : f ∘ₗ DF ∈ (ker D).dualAnnihilator := by
    refine (Submodule.mem_dualAnnihilator _).2 fun v hv ↦ ?_
    have hv' : f (DF v) ∈ ((ker D).map DF).map f := ⟨DF v, ⟨v, hv, rfl⟩, rfl⟩
    rwa [hf, Submodule.mem_bot] at hv'
  rw [← range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨g, hg⟩ := hmem
  exact ⟨f, hf0, g, hg.symm⟩

end Lagrange

end LinearMap
