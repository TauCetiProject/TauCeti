/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.LinearAlgebra.LinearPMap.Restrict

/-!
# Extending a partial operator to one with a prescribed eigenbasis

Let `E` be a vector space of finite dimension `d` over a field `K`, and let `f : E →ₗ.[K] E` be a
partial linear map whose domain contains no nonzero `f`-invariant submodule. Then for any `d`
pairwise distinct scalars `μ i` there is an endomorphism `B` of `E` extending `f` with an
eigenbasis `b` such that `B (b i) = μ i • b i`. No algebraic closure of `K` is needed.

The hypothesis cannot be dropped: if `f` is defined on a line `K ∙ x` with `f x = x`, then every
extension has `x` as an eigenvector of eigenvalue `1`, so the spectrum cannot be prescribed.

This is Lemme 2.18 of Colmez–Dospinescu–Nizioł's study of the p-adic cohomology of the Drinfeld
tower.

## Main results

* `LinearPMap.exists_extend_eigenbasis`: the extension with a prescribed eigenbasis.

## Implementation notes

The source completes companion blocks along maximal `f`-chains. We argue instead along a flag
of submodules `N`, each invariant under `f`, the last eigenvalue `c` peeled off at each step.
The image of the domain part of `N` under `f - c` has dimension at most that of the domain part,
which is smaller than `N` since no nonzero submodule of the domain is invariant. So it lies in a
hyperplane `N'` of `N`, which is again invariant. An extension on `N'` with the remaining
eigenvalues is glued to `f` on the domain part of `N` and shifted so that `B - c` maps `N` into
`N'`. Since `c` is not an eigenvalue on `N'`, the map `B - c` is onto `N'` from `N'`, which gives
an eigenvector of eigenvalue `c` in `N` outside `N'`.

## References

* P. Colmez, G. Dospinescu, W. Nizioł, *Cohomologie p-adique de la tour de Drinfeld : le cas de
  la dimension 1*, J. Amer. Math. Soc. 33 (2020), Lemme 2.18.
-/

public section

namespace LinearPMap

open Module Submodule

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

omit [FiniteDimensional K E] in
/-- The linear map `g - c` on the domain of `g`, evaluated through the coercion. -/
private theorem sub_smul_subtype_apply (g : E →ₗ.[K] E) (c : K) (z : g.domain) :
    (g.toFun - c • g.domain.subtype) z = g z - c • (z : E) := by
  rw [LinearMap.sub_apply, toFun_eq_coe, LinearMap.smul_apply, Submodule.subtype_apply]

/-- One step of the flag: a submodule `N` invariant under `f` and not contained in its domain
has a hyperplane `N'` that is again invariant, contains `(f - c) x` for each domain vector `x`
of `N`, and misses some vector `y` of `N`. -/
private theorem exists_hyperplane {f : E →ₗ.[K] E} {N : Submodule K E} (hNf : f.IsInvariant N)
    (hN : ¬N ≤ f.domain) (c : K) :
    ∃ N' : Submodule K E, ∃ y ∈ N, N' ≤ N ∧ y ∉ N' ∧ finrank K N' + 1 = finrank K N ∧
      ∀ x : f.domain, (x : E) ∈ N → f x - c • (x : E) ∈ N' := by
  -- `R` is the image of the domain part of `N` under `f - c`.
  set F := f.domRestrict N
  set R := LinearMap.range (F.toFun - c • F.domain.subtype)
  have hFx (x : f.domain) (hx : (x : E) ∈ N) : f x - c • (x : E) ∈ R := by
    refine ⟨⟨x, hx, x.property⟩, ?_⟩
    rw [sub_smul_subtype_apply]
    exact congrArg (· - c • (x : E)) (domRestrict_apply rfl)
  have hRN : R ≤ N := by
    rintro _ ⟨z, rfl⟩
    have hz := z.property
    have hFz : F z = f ⟨z, hz.2⟩ := domRestrict_apply rfl
    rw [sub_smul_subtype_apply, hFz]
    refine N.sub_mem ?_ (N.smul_mem c hz.1)
    exact hNf.apply_mem ⟨z, hz.2⟩ hz.1
  have hR : finrank K R < finrank K N :=
    (LinearMap.finrank_range_le _).trans_lt <| Submodule.finrank_lt_finrank_of_lt <|
      inf_le_left.lt_of_ne fun h ↦ hN (h ▸ inf_le_right)
  obtain ⟨y, hyN, hyR⟩ := exists_mem_notMem_of_lt (hRN.lt_of_ne fun h ↦ (h ▸ hR).false)
  obtain ⟨φ, hφy, hφR⟩ := exists_dual_map_eq_bot_of_notMem hyR inferInstance
  have hRφ : R ≤ LinearMap.ker φ := LinearMap.le_ker_iff_map.2 hφR
  refine ⟨N ⊓ LinearMap.ker φ, y, hyN, inf_le_left, fun h ↦ hφy h.2, ?_,
    fun x hx ↦ ⟨hRN (hFx x hx), hRφ (hFx x hx)⟩⟩
  -- `N` is spanned by the hyperplane `N ∩ ker φ` and `y`.
  have hsup : N ⊓ LinearMap.ker φ ⊔ K ∙ y = N := by
    rw [inf_sup_assoc_of_le _ ((span_singleton_le_iff_mem _ _).2 hyN), sup_comm (LinearMap.ker φ),
      LinearMap.span_singleton_sup_ker_eq_top φ hφy, inf_top_eq]
  rw [← finrank_sup_span_singleton (p := N ⊓ LinearMap.ker φ) fun h ↦ hφy h.2, hsup]

omit [FiniteDimensional K E] in
/-- Gluing along the flag: `f` on the domain part of `N` and an extension `B'` of `f` on a
submodule `N' ≤ N` preserved by `B'` glue to an endomorphism `B` such that `B - c` maps `E` into
`N'`, provided `f - c` maps the domain part of `N` into `N'`. -/
private theorem exists_glue {f : E →ₗ.[K] E} {N N' : Submodule K E} {c : K}
    (hfN' : ∀ x : f.domain, (x : E) ∈ N → f x - c • (x : E) ∈ N') {B' : Module.End K E}
    (hB'f : ∀ x : f.domain, (x : E) ∈ N' → B' x = f x) (hB'N' : ∀ x ∈ N', B' x ∈ N') :
    ∃ B : Module.End K E, (∀ x : f.domain, (x : E) ∈ N → B x = f x) ∧
      (∀ x ∈ N', B x = B' x) ∧ ∀ x, B x - c • x ∈ N' := by
  have hagree : ∀ (x : (f.domRestrict N).domain) (z : (B'.toPMap N').domain),
      (x : E) = z → f.domRestrict N x = B'.toPMap N' z := fun x z hxz ↦ by
    have hx := x.property
    have h₁ : f.domRestrict N x = f ⟨x, hx.2⟩ := domRestrict_apply rfl
    have h₂ : B'.toPMap N' z = B' z := LinearMap.toPMap_apply B' N' z
    rw [h₁, h₂, ← hxz]
    exact (hB'f ⟨x, hx.2⟩ (hxz ▸ z.property)).symm
  set D := (f.domRestrict N).sup (B'.toPMap N') hagree
  have hD (z : D.domain) : D z - c • (z : E) ∈ N' := by
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sup.1 z.property
    have h₁ : f.domRestrict N ⟨a, ha⟩ = f ⟨a, ha.2⟩ := domRestrict_apply rfl
    have h₂ : B'.toPMap N' ⟨b, hb⟩ = B' b := LinearMap.toPMap_apply B' N' ⟨b, hb⟩
    rw [sup_apply hagree ⟨a, ha⟩ ⟨b, hb⟩ z hab, h₁, h₂, ← hab, smul_add, add_sub_add_comm]
    exact N'.add_mem (hfN' ⟨a, ha.2⟩ ha.1) (N'.sub_mem (hB'N' b hb) (N'.smul_mem c hb))
  -- Extend `D - c` to a map `E → N'` and add `c` back.
  obtain ⟨g, hg⟩ := LinearMap.exists_extend <|
    (D.toFun - c • D.domain.subtype).codRestrict N' fun z ↦ sub_smul_subtype_apply D c z ▸ hD z
  set B : Module.End K E := c • 1 + N'.subtype ∘ₗ g
  have hBD (z : D.domain) : B z = D z := by
    have hgz : (g z : E) = D z - c • (z : E) := congr(($hg z : E))
    simp [B, hgz]
  refine ⟨B, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ by simp [B]⟩
  · rw [hBD ⟨x, mem_sup_left ⟨hx, x.property⟩⟩,
      ← (LinearPMap.left_le_sup _ _ hagree).2 (x := ⟨x, hx, x.property⟩) rfl]
    exact domRestrict_apply rfl
  · rw [hBD ⟨x, mem_sup_right hx⟩, ← (LinearPMap.right_le_sup _ _ hagree).2 (x := ⟨x, hx⟩) rfl]
    exact LinearMap.toPMap_apply B' N' ⟨x, hx⟩

omit [FiniteDimensional K E] in
/-- The new eigenvector: if `B - c` maps `E` into `N'`, and `N'` is spanned by eigenvectors of `B`
whose eigenvalues differ from `c`, then every `y` is congruent modulo `N'` to an eigenvector of
eigenvalue `c`. -/
private theorem exists_sub_mem_apply_eq_smul {B : Module.End K E} {N' : Submodule K E} {c : K}
    (hB : ∀ x, B x - c • x ∈ N') {k : ℕ} {v : Fin k → E} {μ : Fin k → K}
    (hv : span K (Set.range v) = N') (hBv : ∀ i, B (v i) = μ i • v i) (hμ : ∀ i, μ i ≠ c)
    (y : E) : ∃ n ∈ N', B (y - n) = c • (y - n) := by
  -- `B - c` maps `N'` onto `N'`.
  have honto : N' ≤ N'.map (B - c • 1) := by
    rw [← hv, span_le, Set.range_subset_iff]
    intro i
    refine ⟨(μ i - c)⁻¹ • v i, smul_mem _ _ (subset_span ⟨i, rfl⟩), ?_⟩
    simp [hBv, ← sub_smul, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 (hμ i))]
  obtain ⟨n, hn, hny⟩ := honto (hB y)
  refine ⟨n, hn, ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at hny
  rw [LinearMap.map_sub, smul_sub, sub_eq_sub_iff_sub_eq_sub]
  exact hny.symm

/-- The statement behind `exists_extend_eigenbasis`, relative to an `f`-invariant submodule `N`
of dimension `k`: some endomorphism agrees with `f` on the domain part of `N`, preserves `N`, and
has `k` linearly independent eigenvectors in `N` with the prescribed distinct eigenvalues. -/
private theorem exists_extend_eigenvectors_of_isInvariant {f : E →ₗ.[K] E}
    (hf : ∀ T : Submodule K E, T ≤ f.domain → f.IsInvariant T → T = ⊥) (k : ℕ) :
    ∀ N : Submodule K E, finrank K N = k → f.IsInvariant N →
      ∀ μ : Fin k → K, Function.Injective μ →
      ∃ B : Module.End K E, (∀ x : f.domain, (x : E) ∈ N → B x = f x) ∧ (∀ x ∈ N, B x ∈ N) ∧
        ∃ v : Fin k → E, LinearIndependent K v ∧ (∀ i, v i ∈ N) ∧ ∀ i, B (v i) = μ i • v i := by
  induction k with
  | zero =>
    intro N hN _ μ _
    obtain rfl := Submodule.finrank_eq_zero.1 hN
    refine ⟨0, fun x hx ↦ ?_, fun x hx ↦ by simp_all, Fin.elim0, linearIndependent_empty_type,
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    obtain rfl : x = 0 := Subtype.ext ((mem_bot K).1 hx)
    simp
  | succ k ih =>
    intro N hN hNf μ hμ
    -- Peel off the last eigenvalue `c` along an invariant hyperplane `N'` of `N`.
    set c := μ (Fin.last k)
    have hNdom : ¬N ≤ f.domain := fun h ↦ by
      rw [hf N h hNf, finrank_bot] at hN
      omega
    obtain ⟨N', y, hyN, hN'N, hyN', hN'k, hfN'⟩ := exists_hyperplane hNf hNdom c
    have hN'f : f.IsInvariant N' := isInvariant_iff.2 fun x hx ↦ by
      simpa using N'.add_mem (hfN' x (hN'N hx)) (N'.smul_mem c hx)
    obtain ⟨B', hB'f, hB'N', v', hv', hv'N', hB'v'⟩ := ih N' (by omega) hN'f
      (μ ∘ Fin.castSucc) (hμ.comp (Fin.castSucc_injective k))
    obtain ⟨B, hBf, hBB', hBc⟩ := exists_glue hfN' hB'f hB'N'
    have hspan : span K (Set.range v') = N' :=
      eq_of_le_of_finrank_eq (span_le.2 (Set.range_subset_iff.2 hv'N'))
        (by rw [finrank_span_eq_card hv', Fintype.card_fin]; omega)
    obtain ⟨n, hn, he⟩ := exists_sub_mem_apply_eq_smul hBc hspan
      (fun i ↦ (hBB' _ (hv'N' i)).trans (hB'v' i))
      (fun i ↦ hμ.ne (Fin.castSucc_lt_last i).ne) y
    have heN' : y - n ∉ N' := fun h ↦ hyN' (by simpa using N'.add_mem h hn)
    refine ⟨B, hBf, fun x hx ↦ by simpa using N.add_mem (hN'N (hBc x)) (N.smul_mem c hx),
      Fin.snoc v' (y - n), hv'.finSnoc (hspan ▸ heN'), Fin.lastCases ?_ fun i ↦ ?_,
      Fin.lastCases ?_ fun i ↦ ?_⟩
    · simpa using N.sub_mem hyN (hN'N hn)
    · simpa using hN'N (hv'N' i)
    · simpa using he
    · simp [hBB' _ (hv'N' i), hB'v']

/-- **Extension of a partial operator with prescribed spectrum.** Let `f` be a partial linear
map on a finite-dimensional vector space `E` whose domain contains no nonzero `f`-invariant
submodule. Then for every injective family `μ` of scalars indexed by a type of cardinality
`finrank K E`, there is an endomorphism `B` of `E` extending `f` together with a basis `b` of `E`
of eigenvectors, `B (b i) = μ i • b i`. -/
theorem exists_extend_eigenbasis {ι : Type*} [Fintype ι] (f : E →ₗ.[K] E)
    (hf : ∀ T : Submodule K E, T ≤ f.domain → f.IsInvariant T → T = ⊥) {μ : ι → K}
    (hμ : Function.Injective μ) (hι : Fintype.card ι = finrank K E) :
    ∃ B : Module.End K E, (∀ x : f.domain, B x = f x) ∧
      ∃ b : Basis ι K E, ∀ i, B (b i) = μ i • b i := by
  set e := Fintype.equivFinOfCardEq hι
  obtain ⟨B, hBf, -, v, hv, -, hBv⟩ := exists_extend_eigenvectors_of_isInvariant hf _ ⊤
    (finrank_top K E) (isInvariant_iff.2 fun _ _ ↦ mem_top) (μ ∘ e.symm) (hμ.comp e.symm.injective)
  refine ⟨B, fun x ↦ hBf x mem_top,
    basisOfLinearIndependentOfCardEqFinrank' (v ∘ e) (hv.comp e e.injective) hι, fun i ↦ ?_⟩
  simpa using hBv (e i)

end LinearPMap
