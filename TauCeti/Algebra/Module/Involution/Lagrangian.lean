/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Involution.FormDual
public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Basic
import TauCeti.Algebra.Module.Projective.Complement
import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.LinearAlgebra.Submodule.Compl

/-!
# Lagrangians of forms with coefficients in a module with involution

Let `J` be a module with involution on `M` over a ring `R`, and write `D P = Hom_R(P, M)` for the
coefficient dual of a left module. A **Lagrangian** of a pairing `b : P → DP` is a direct summand
`L` of `P` which is its own orthogonal: `x` lies in `L` if and only if `b(x, y) = 0` for all `y` in
`L`. For a nonsingular pairing this says that

`0 → L → P → DL → 0`

is a split exact sequence, whose second map sends `x` to the restriction of `b(x, ·)` to `L`. If
`DL` is projective, then exactness suffices.

A nonsingular form with a Lagrangian is called metabolic. There are two families of examples. The
diagonal is a Lagrangian of `b ⊕ (-b)`; this provides the negatives in the Witt group. For a
reflexive module `Q` and a pairing `ω` on `Q`, there is the **metabolic form** on `Q ⊕ DQ`,

`((q, f), (q', f')) ↦ ω(q, q') + f(q') + J (f'(q))`,

which is nonsingular with Lagrangian `DQ`. Forms of this kind are added to a form whose Poincaré
complex is a boundary to make it metabolic. For `ω = 0` this is the hyperbolic form. In general it
is not hyperbolic: over `𝔽₂`, the form with `Q = 𝔽₂` and `ω(q, q') = q q'` takes the value `1` at a
pair `(x, x)`.

## Main definitions

* `TauCeti.ModuleWithInvolution.IsLagrangian`: Lagrangians of a pairing.
* `TauCeti.ModuleWithInvolution.metabolicForm`: the metabolic form on `Q ⊕ DQ` given by a pairing
  on a reflexive module `Q`.

## Main results

* `TauCeti.ModuleWithInvolution.isLagrangian_iff_of_apply_eq`: the comparison with Lagrangians of
  bilinear forms, for coefficients which embed into the base ring.
* `TauCeti.ModuleWithInvolution.IsLagrangian.mkQ_comp_bijective`: for a nonsingular pairing `b` the
  quotient of `P` by a Lagrangian `N` is isomorphic to `DN`, by a map given by `b⁻¹`.
* `TauCeti.ModuleWithInvolution.IsLagrangian.inverseForm_comp_formDualMap_mkQ` and
  `TauCeti.ModuleWithInvolution.IsLagrangian.inverseForm_comp_bijective`: for a Lagrangian `N` of a
  nonsingular pairing `b`, the inverse form of `b` vanishes on `D(P ⧸ N)`. If `b` is symmetric, it
  pairs `D(P ⧸ N)` nonsingularly with `DN`.
* `TauCeti.ModuleWithInvolution.isLagrangian_range`: the range of a map `j : L → P` is a Lagrangian
  if `L → P → DL → 0` is exact and `DL` is projective.
* `TauCeti.ModuleWithInvolution.isLagrangian_range_prod_id_id`: the diagonal is a Lagrangian of
  `b ⊕ (-b)`.
* `TauCeti.ModuleWithInvolution.isLagrangian_metabolicForm`: the dual `DQ` is a Lagrangian of the
  metabolic form.
* `TauCeti.ModuleWithInvolution.exists_add_apply_eq_metabolicForm_apply_self_iff`: a diagonal value
  of the metabolic form of `ω` is a norm if and only if the corresponding one of `ω` is.
* `TauCeti.ModuleWithInvolution.exists_metabolicForm_prodForm_apply_eq`: a metabolic form and
  the hyperbolic form become isometric after adding the same suitable form to both.
* `TauCeti.ModuleWithInvolution.IsLagrangian.exists_metabolicForm_apply_eq`: a nonsingular symmetric
  form with a Lagrangian is isometric to a metabolic form.

## References

* B. Calmès, E. Dotto, Y. Harpaz, F. Hebestreit, M. Land, K. Moi, D. Nardin, T. Nikolaus and
  W. Steimle, *Hermitian K-theory for stable ∞-categories III: Grothendieck–Witt groups of
  rings*, arXiv:2009.07225v4, Remark 1.2.4.
-/

public section

namespace TauCeti.ModuleWithInvolution

variable {R M P Q L : Type*} [Ring R] [AddCommGroup M] [Module R M] {J : ModuleWithInvolution R M}
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] [AddCommGroup L] [Module R L]

/-! ### Lagrangians -/

/-- A **Lagrangian** of a pairing `b : P → DP`: a direct summand of `P` which is equal to its own
orthogonal. -/
structure IsLagrangian (b : P →ₗ[R] J.FormDual P) (N : Submodule R P) : Prop where
  /-- A Lagrangian is a direct summand. -/
  isComplemented : IsComplemented N
  /-- A Lagrangian consists of the elements orthogonal to it. -/
  mem_iff (x : P) : x ∈ N ↔ ∀ y ∈ N, b x y = 0

variable {b : P →ₗ[R] J.FormDual P} {b' : Q →ₗ[R] J.FormDual Q} {N : Submodule R P}

/-- The pairing vanishes on a Lagrangian. -/
theorem IsLagrangian.apply_eq_zero (h : IsLagrangian b N) {x y : P} (hx : x ∈ N) (hy : y ∈ N) :
    b x y = 0 :=
  (h.mem_iff x).1 hx y hy

/-- A Lagrangian of a pairing is one of its negative. -/
@[simp]
theorem isLagrangian_neg_iff : IsLagrangian (-b) N ↔ IsLagrangian b N := by
  constructor <;> exact fun h ↦ ⟨h.isComplemented, fun x ↦ by simpa using h.mem_iff x⟩

/-- The zero module is a Lagrangian of every form on it. -/
theorem isLagrangian_of_subsingleton [Subsingleton P] (b : P →ₗ[R] J.FormDual P)
    (N : Submodule R P) : IsLagrangian b N where
  isComplemented := ⟨⊤, by rw [Subsingleton.elim N ⊥]; exact isCompl_bot_top⟩
  mem_iff x := by simp [Subsingleton.elim x 0]

/-- An isometry carries Lagrangians to Lagrangians. -/
theorem IsLagrangian.map (h : IsLagrangian b N) (g : P ≃ₗ[R] Q)
    (hg : ∀ x y, b' (g x) (g y) = b x y) : IsLagrangian b' (N.map g.toLinearMap) where
  isComplemented := by
    obtain ⟨U, hU⟩ := h.isComplemented
    exact ⟨_, Submodule.isCompl_map g hU⟩
  mem_iff := g.surjective.forall.2 fun x ↦ by
    rw [Submodule.mem_map_equiv, g.symm_apply_apply, h.mem_iff x, g.surjective.forall]
    simp [hg]

/-- Let `B` be a reflexive bilinear form which is the composition of a pairing `b` with an injective
map `i` from the coefficients to a commutative ring. Then `B` and `b` have the same Lagrangians. -/
theorem isLagrangian_iff_of_apply_eq {S N F : Type*} [CommRing S] [AddCommGroup N] [Module S N]
    {J : ModuleWithInvolution S N} [Module S P] {b : P →ₗ[S] J.FormDual P}
    {B : LinearMap.BilinForm S P} (hB : B.IsRefl) [FunLike F N S] [ZeroHomClass F N S] (i : F)
    (hi : Function.Injective i) (h : ∀ x y, B x y = i (b x y)) {L : Submodule S P} :
    B.IsLagrangian L ↔ IsLagrangian b L := by
  have hmem (x : P) : x ∈ B.orthogonal L ↔ ∀ y ∈ L, b x y = 0 := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    refine forall₂_congr fun y _ ↦ ?_
    rw [hB.eq_iff, h, map_eq_zero_iff i hi]
  refine ⟨fun hL ↦ ⟨hL.isComplemented, fun x ↦ ?_⟩, fun hL ↦ ⟨hL.isComplemented, ?_⟩⟩
  · rw [← hmem, hL.orthogonal_eq]
  · exact Submodule.ext fun x ↦ (hmem x).trans (hL.mem_iff x).symm

/-- The product of Lagrangians is a Lagrangian of the orthogonal sum. -/
theorem IsLagrangian.prod {b : P ≃ₗ[R] J.FormDual P} {b' : Q ≃ₗ[R] J.FormDual Q}
    {N' : Submodule R Q} (h : IsLagrangian b.toLinearMap N) (h' : IsLagrangian b'.toLinearMap N') :
    IsLagrangian (J.prodForm b b').toLinearMap (N.prod N') where
  isComplemented := by
    obtain ⟨U, hU⟩ := h.isComplemented
    obtain ⟨U', hU'⟩ := h'.isComplemented
    exact ⟨U.prod U', hU.prod hU'⟩
  mem_iff x := by
    rw [Submodule.mem_prod, h.mem_iff, h'.mem_iff]
    refine ⟨fun hx y hy ↦ ?_, fun hx ↦ ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩⟩
    · simpa using congr($(hx.1 y.1 hy.1) + $(hx.2 y.2 hy.2))
    · simpa using hx (y, 0) ⟨hy, N'.zero_mem⟩
    · simpa using hx (0, y) ⟨N.zero_mem, hy⟩

/-- For a Lagrangian `N` of a nonsingular pairing `b` on `P` and a retraction `r : P → N`, the map
`DN → P ⧸ N` which sends `f` to the class of `b⁻¹(f ∘ r)` is bijective. It is the inverse of the
isomorphism induced by `x ↦ b(x, ·)`. -/
theorem IsLagrangian.mkQ_comp_bijective {b : P ≃ₗ[R] J.FormDual P}
    (h : IsLagrangian b.toLinearMap N) {r : P →ₗ[R] N} (hr : r ∘ₗ N.subtype = LinearMap.id) :
    Function.Bijective (N.mkQ ∘ₗ b.symm.toLinearMap ∘ₗ J.formDualMap r) := by
  have hr' (y : N) : r y = y := LinearMap.congr_fun hr y
  refine ⟨(injective_iff_map_eq_zero _).2 fun f hf ↦ FormDual.ext fun y ↦ ?_, fun x ↦ ?_⟩
  · have hf' : b.symm (J.formDualMap r f) ∈ N := by simpa using hf
    simpa [hr'] using h.apply_eq_zero hf' y.property
  · obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    refine ⟨J.formDualMap N.subtype (b x), (Submodule.Quotient.eq N).2 ?_⟩
    rw [h.mem_iff]
    intro y hy
    simpa [sub_eq_zero] using congrArg (fun z : N ↦ b x z) (hr' ⟨y, hy⟩)

/-- For a Lagrangian `N` of a nonsingular pairing `b` on `P`, the inverse form of `b` vanishes on
`D(P ⧸ N)`, the functionals which vanish on `N`. -/
theorem IsLagrangian.inverseForm_comp_formDualMap_mkQ {b : P ≃ₗ[R] J.FormDual P}
    (h : IsLagrangian b.toLinearMap N) :
    J.formDualMap (J.formDualMap N.mkQ) ∘ₗ J.inverseForm b ∘ₗ J.formDualMap N.mkQ = 0 := by
  ext f g
  have hf : b.symm (J.formDualMap N.mkQ f) ∈ N := (h.mem_iff _).2 fun y hy ↦ by
    simp [(Submodule.Quotient.mk_eq_zero N).2 hy]
  simp [(Submodule.Quotient.mk_eq_zero N).2 hf]

/-- For a Lagrangian `N` of a nonsingular symmetric pairing `b` on `P` and a retraction `r : P → N`,
the inverse form of `b` restricts to a nonsingular pairing of `DN`, included in `DP` by `r`, with
`D(P ⧸ N)`. -/
theorem IsLagrangian.inverseForm_comp_bijective {b : P ≃ₗ[R] J.FormDual P}
    (h : IsLagrangian b.toLinearMap N) (hb : J.formTranspose b.toLinearMap = b.toLinearMap)
    {r : P →ₗ[R] N} (hr : r ∘ₗ N.subtype = LinearMap.id) :
    Function.Bijective (J.formDualMap (J.formDualMap N.mkQ) ∘ₗ J.inverseForm b ∘ₗ
      J.formDualMap r) := by
  have hcomp : J.formDualMap (J.formDualMap N.mkQ) ∘ₗ J.inverseForm b ∘ₗ J.formDualMap r =
      J.formDualEval (P ⧸ N) ∘ₗ N.mkQ ∘ₗ b.symm.toLinearMap ∘ₗ J.formDualMap r := by
    ext; simp
  obtain ⟨U, hU⟩ := h.isComplemented
  let s : (P ⧸ N) →ₗ[R] P := U.subtype ∘ₗ (N.quotientEquivOfIsCompl U hU).toLinearMap
  have hs : N.mkQ ∘ₗ s = LinearMap.id :=
    LinearMap.ext (Submodule.mk_quotientEquivOfIsCompl_apply hU)
  rw [hcomp, LinearMap.coe_comp]
  exact (J.formDualEval_bijective_of_comp_eq_id s _ hs
    (J.formDualEval_bijective_of_formTranspose_eq hb b.bijective)).comp (h.mkQ_comp_bijective hr)

/-- **Lagrangians from exact sequences.** Let `b` be a pairing on `P` and `j : L → P` a linear map
such that `L → P → DL → 0` is exact, where the second map sends `x` to `b(x, j ·)`. If `DL` is
projective, then the range of `j` is a Lagrangian. -/
theorem isLagrangian_range [Module.Projective R (J.FormDual L)] (j : L →ₗ[R] P)
    (h : Function.Exact j (J.formDualMap j ∘ₗ b))
    (hs : Function.Surjective (J.formDualMap j ∘ₗ b)) : IsLagrangian b (LinearMap.range j) where
  isComplemented := by
    rw [← h.linearMap_ker_eq]
    exact LinearMap.isComplemented_ker_of_surjective _ hs
  mem_iff x := by
    rw [LinearMap.mem_range, ← Set.mem_range, ← h x]
    simp [DFunLike.ext_iff]

/-- **The diagonal** is a Lagrangian of `b ⊕ (-b)`. -/
theorem isLagrangian_range_prod_id_id (b : P ≃ₗ[R] J.FormDual P) :
    IsLagrangian (J.prodForm b (b.trans (LinearEquiv.neg R))).toLinearMap
      (LinearMap.range (LinearMap.id.prod LinearMap.id : P →ₗ[R] P × P)) where
  isComplemented := ⟨_, LinearMap.isCompl_range_ker_of_leftInverse (g := LinearMap.fst R P P)
    fun _ ↦ rfl⟩
  mem_iff x := by
    have hx : (∀ y, b x.1 y - b x.2 y = 0) ↔ x.1 = x.2 := by
      simp [sub_eq_zero, ← DFunLike.ext_iff]
    simpa [Prod.ext_iff, ← sub_eq_add_neg] using hx.symm

/-! ### Metabolic forms -/

variable (h : Function.Bijective (J.formDualEval Q)) (ω : Q →ₗ[R] J.FormDual Q)

/-- The **metabolic form** on `Q ⊕ DQ` given by a pairing `ω` on a reflexive module `Q`:
`((q, f), (q', f')) ↦ ω(q, q') + f(q') + J (f'(q))`. -/
noncomputable def metabolicForm : (Q × J.FormDual Q) ≃ₗ[R] J.FormDual (Q × J.FormDual Q) :=
  ((LinearEquiv.ofBijective _ h).skewProd (.refl R _) ω).trans <|
    (LinearEquiv.prodComm R _ _).trans (J.formDualProdEquiv _ _)

@[simp]
theorem metabolicForm_apply (x y : Q × J.FormDual Q) :
    metabolicForm h ω x y = x.2 y.1 + ω x.1 y.1 + J (y.2 x.1) := by
  simp [metabolicForm]

/-- The diagonal value of the metabolic form of `ω` at `(q, f)` is a norm `a + J a` if and only if
the diagonal value of `ω` at `q` is. -/
theorem exists_add_apply_eq_metabolicForm_apply_self_iff (x : Q × J.FormDual Q) :
    (∃ a, a + J a = metabolicForm h ω x x) ↔ ∃ a, a + J a = ω x.1 x.1 := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a - x.2 x.1, ?_⟩
    rw [metabolicForm_apply] at ha
    rw [map_sub, sub_add_sub_comm, ha]
    abel
  · rintro ⟨a, ha⟩
    refine ⟨a + x.2 x.1, ?_⟩
    rw [metabolicForm_apply, ← ha, map_add]
    abel

/-- The metabolic form given by a symmetric pairing is symmetric. -/
theorem formTranspose_metabolicForm (hω : J.formTranspose ω = ω) :
    J.formTranspose (metabolicForm h ω).toLinearMap = (metabolicForm h ω).toLinearMap := by
  refine LinearMap.ext fun x ↦ FormDual.ext fun y ↦ ?_
  simp [apply_eq_apply_swap_of_formTranspose_eq hω]
  abel

/-- **The dual `DQ` is a Lagrangian** of the metabolic form on `Q ⊕ DQ`. -/
theorem isLagrangian_metabolicForm :
    IsLagrangian (metabolicForm h ω).toLinearMap (Submodule.snd R Q (J.FormDual Q)) where
  isComplemented := ⟨_, (Submodule.isCompl_fst_snd ..).symm⟩
  mem_iff x := by
    have hx : (∀ f : J.FormDual Q, J (f x.1) = 0) ↔ x.1 = 0 := by
      rw [← map_eq_zero_iff _ h.injective]
      simp [DFunLike.ext_iff]
    simpa [Prod.forall] using hx.symm

/-- **Splitting off a hyperbolic form.** Let `b` be a nonsingular symmetric pairing on `P` and let
`u : Q → P` be a map along which `b` pulls back to `-ω`. Then the sums of `b` with the metabolic
form of `ω` and with the hyperbolic form on `Q ⊕ DQ` are isometric. -/
theorem exists_metabolicForm_prodForm_apply_eq {ω} {b : P ≃ₗ[R] J.FormDual P}
    (hb : J.formTranspose b.toLinearMap = b.toLinearMap) (u : Q →ₗ[R] P)
    (hu : ∀ q q', b (u q) (u q') = -ω q q') :
    ∃ g : ((Q × J.FormDual Q) × P) ≃ₗ[R] ((Q × J.FormDual Q) × P), ∀ x y,
      J.prodForm (metabolicForm h ω) b (g x) (g y) = J.prodForm (metabolicForm h 0) b x y := by
  -- The vectors `(q, u q)` span a second isotropic copy of `Q`, still dual to `DQ`; the elements of
  -- `P` are corrected in `DQ` to become orthogonal to it.
  let v : P →ₗ[R] J.FormDual Q := J.formDualMap u ∘ₗ b.toLinearMap
  refine ⟨
    { toFun x := ((x.1.1, x.1.2 - v x.2), x.2 + u x.1.1)
      invFun x := ((x.1.1, x.1.2 + v (x.2 - u x.1.1)), x.2 - u x.1.1)
      map_add' x y := by ext <;> simp <;> abel
      map_smul' r x := by ext <;> simp [smul_sub]
      left_inv x := by simp
      right_inv x := by simp }, fun x y ↦ ?_⟩
  have h₁ : J (b y.2 (u x.1.1)) = b (u x.1.1) y.2 := apply_eq_apply_swap_of_formTranspose_eq hb _ _
  simp [v, hu, h₁]
  abel

/-- **Forms with a Lagrangian are metabolic forms.** Let `N` be a Lagrangian of a nonsingular
symmetric pairing `b` on `P`, with complement `U`. Then `U` is reflexive, and `b` is isometric to
the metabolic form on `U ⊕ DU` given by the restriction of `b` to `U`. -/
theorem IsLagrangian.exists_metabolicForm_apply_eq {b : P ≃ₗ[R] J.FormDual P}
    (hN : IsLagrangian b.toLinearMap N) (hb : J.formTranspose b.toLinearMap = b.toLinearMap)
    {U : Submodule R P} (hU : IsCompl N U) :
    ∃ (h : Function.Bijective (J.formDualEval U)) (g : (U × J.FormDual U) ≃ₗ[R] P), ∀ x y,
      b (g x) (g y) =
        metabolicForm h (J.formDualMap U.subtype ∘ₗ b.toLinearMap ∘ₗ U.subtype) x y := by
  let π : P →ₗ[R] U := U.projectionOnto N hU.symm
  have hπ (u : U) : π u = u := U.projectionOnto_apply_left hU.symm u
  have hπN (x : P) : π x = 0 ↔ x ∈ N := U.projectionOnto_apply_eq_zero_iff hU.symm
  have h : Function.Bijective (J.formDualEval U) := J.formDualEval_bijective_of_comp_eq_id _ _
    (U.projectionOnto_comp_subtype hU.symm)
    (J.formDualEval_bijective_of_formTranspose_eq hb b.bijective)
  -- The Lagrangian is identified with `DU` by `f ↦ b⁻¹(f ∘ π)`.
  let n : J.FormDual U →ₗ[R] P := b.symm.toLinearMap ∘ₗ J.formDualMap π
  have hn (f : J.FormDual U) (x : P) : b (n f) x = f (π x) := by simp [n]
  have hnN (f : J.FormDual U) : n f ∈ N :=
    (hN.mem_iff _).2 fun y hy ↦ by simp [hn, (hπN y).2 hy]
  let g : U × J.FormDual U →ₗ[R] P := U.subtype.coprod n
  have hg (x y : U × J.FormDual U) : b (g x) (g y) =
      metabolicForm h (J.formDualMap U.subtype ∘ₗ b.toLinearMap ∘ₗ U.subtype) x y := by
    have h₁ : b x.1 (n y.2) = J (y.2 x.1) := by
      simpa [hn, hπ] using (apply_eq_apply_swap_of_formTranspose_eq hb (n y.2) x.1).symm
    simp [g, h₁, hn, hπ, (hπN _).2 (hnN y.2)]
    abel
  refine ⟨h, .ofBijective g ⟨(injective_iff_map_eq_zero g).2 fun x hx ↦ ?_, fun x ↦ ?_⟩, hg⟩
  · refine (metabolicForm h (J.formDualMap U.subtype ∘ₗ b.toLinearMap ∘ₗ
      U.subtype)).map_eq_zero_iff.1 (FormDual.ext fun y ↦ ?_)
    rw [← hg, hx, map_zero, zero_apply, zero_apply]
  · have hx (y : P) : y - π y ∈ N := (hπN _).1 (by rw [map_sub, hπ, sub_self])
    refine ⟨(π x, J.formDualMap U.subtype (b (x - π x))), ?_⟩
    have hnx : n (J.formDualMap U.subtype (b (x - π x))) = x - π x :=
      b.injective <| FormDual.ext fun y ↦ by
        rw [hn, formDualMap_apply, Submodule.subtype_apply, ← sub_eq_zero, ← map_sub, ← neg_sub y,
          map_neg, neg_eq_zero]
        exact hN.apply_eq_zero (hx x) (hx y)
    simp only [g, LinearMap.coprod_apply, hnx, Submodule.subtype_apply, add_sub_cancel]

end TauCeti.ModuleWithInvolution
