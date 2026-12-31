/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations

/-!
# Submodules under a linear map

`Submodule.map` preserves arbitrary suprema (`Submodule.map_iSup`), and along an injective map it
also preserves infima (`Submodule.map_inf`) and hence disjointness (`Submodule.disjoint_map`).  This
file records what those facts say about a family of submodules indexed by a `Finset`: pushing it
forward along a (semi)linear map turns a spanning family into one spanning the range of the map,
and along an injective map it leaves an independent family independent.

The finite-set form is what a decomposition of a module into a `Finset` of submodules needs, as in
`TauCeti/RingTheory/KrullSchmidt/Existence.lean`, when it is transported along a linear map. An
injective semilinear endomorphism mapping a finite submodule `N` into itself is surjective on `N`,
so `N.map f = N`; this applies both to regular scalar actions on finite submodules and to
regular-determinant matrix maps on finite product submodules `I^ι`.

The file also describes two maps between submodule lattices: the inverse of the interval
isomorphism `Submodule.mapIic` is the inverse image along the inclusion, and an injective map
restricted to `B` carries the trace `A.comap B.subtype` of `A` in `B` onto the trace of `A.map f`
in `B.map f`. The subquotient identifications in
`TauCeti/Algebra/Module/Submodule/Quotient/Basic.lean` use both. For a surjective semilinear map,
inverse image identifies the target's submodules with the source's submodules containing the
kernel, including when the scalar homomorphism is a surjection rather than an isomorphism. For a
scalar tower `k`-`A`-`M` and any `k`-submodule `I` of `A`, every `A`-linear map sends the scalar
product `I • ⊤` into `I • ⊤` (`Submodule.map_mem_smul_top`).

## Main results

* `LinearMap.subtype_comp_submoduleMap`: the map to the image commutes with the inclusions
  of the submodule and its image.
* `LinearMap.submoduleComapOrderIsoOfSurjective`: submodule correspondence along a surjection.
* `LinearMap.isCoatomic_submodule_range`: coatomicity passes to the range.
* `Submodule.comap_sup_eq_of_le_range`, `Submodule.comap_sup_of_surjective`: inverse image
  preserves binary suprema when one submodule lies in the range, in particular along a surjection.
* `Submodule.comap_sup_eq_top_iff_of_surjective`: along a surjection, two inverse images span the
  source exactly when the two submodules span the target.
* `LinearMap.sup_image_map_eq_range_of_sup_eq_top`: a finite family of submodules spanning the
  whole module is carried to one spanning the range of the map.
* `LinearMap.supIndep_image_map`: an injective linear map carries an independent finite
  family of submodules to an independent one.
* `Submodule.map_eq_span_of_span_eq_top`: the image of a submodule spanned by a family of its
  vectors (for instance a basis, via `Module.Basis.span_eq`) is spanned by the images of those
  vectors.
* `Submodule.map_eq_self_of_finite`: an injective semilinear endomorphism stabilizing a finite
  submodule `N` maps `N` onto itself.
* `LinearMap.map_span_singleton_of_apply_eq_smul`: a linear endomorphism maps the line through
  an eigenvector with a unit eigenvalue onto itself.
* `Submodule.mapsTo_ne_zero_of_injective`, `Submodule.mapsTo_ne_zero_of_eq_smul`: an injective map,
  and a map acting on a submodule by a nonzero scalar, preserve its nonzero elements.
* `Submodule.mapIic_symm_apply`: the inverse of `Submodule.mapIic` takes inverse images along the
  inclusion.
* `Submodule.isAtom_map_subtype_iff`: the inclusion of a submodule preserves and reflects atoms.
* `Submodule.map_equiv_eq_iff`: a semilinear equivalence carries `p` onto `q` exactly when it
  maps a vector into `q` precisely when the vector lies in `p`.
* `LinearEquiv.map_comap_subtype_ofSubmodules`: a semilinear equivalence restricted to `p` and
  `e(p)` carries the trace of `W` in `p` onto the trace of `e(W)` in `e(p)`.
* `LinearEquiv.ofSubmodules_ofBijective_apply`: the restriction to `p` and `q` of the equivalence
  defined by a bijective map `f` agrees with `f.restrict`.
* `Submodule.map_map_symm_trans`: moving `p` by `e₀` and then by `e₀.symm.trans e` is moving it
  by `e`.
* `Submodule.map_mem_smul_top`: every `A`-linear map sends `I • ⊤` into `I • ⊤` for any
  `k`-submodule `I` of `A`.
* `Submodule.inf_restrictScalars_eq_map_comap`: `P ⊓ W` is the image of the pullback of `P` to a
  submodule `W` over a larger ring of scalars.
* `LinearMap.map_equivMapOfInjective_comap_subtype`: the restriction of an injective map to `B`
  carries the trace of `A` in `B` onto the trace of `A.map f` in `B.map f`.
* `Submodule.comap_comap_of_leftInverse`: `(P.comap g).comap f = P` when `g ∘ f = id`.
* `Submodule.map_comap_le_comap_of_intertwine`: if `g` carries `Q` into `Q'` and
  `g ∘ η = η' ∘ f`, then `f` maps `Q.comap η` into `Q'.comap η'`.
* `Submodule.iSup_map_le_comap_iSup_map`: if `f` carries `P` into `P'` and `η' j ∘ f = g ∘ η j` for
  all `j`, then `g` maps the sum of the `P.map (η j)` into the sum of the `P'.map (η' j)`.
* `LinearMap.bijective_restrict_iff`: the restriction of a semilinear map to submodules `p` and `q`
  is bijective if and only if the map is a bijection from `p` to `q`.
-/

public section

namespace Submodule

variable {R R₂ M M₂ ι : Type*} [Semiring R] [Semiring R₂]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid M₂] [Module R₂ M₂]
variable {σ₁₂ : R →+* R₂} [RingHomSurjective σ₁₂]

/-- The image of a submodule spanned by a family of its vectors is spanned by the images of those
vectors. -/
theorem map_eq_span_of_span_eq_top (p : Submodule R M) {v : ι → p}
    (hv : span R (Set.range v) = ⊤) (f : M →ₛₗ[σ₁₂] M₂) :
    p.map f = span R₂ (Set.range fun i ↦ f (v i)) := by
  conv_lhs => rw [← (span_range_subtype_eq_top_iff p fun i ↦ (v i).property).1 hv]
  rw [map_span, ← Set.range_comp, Function.comp_def]

/-- The image of the line spanned by `x` is the line spanned by `f x`. -/
theorem map_span_singleton (f : M →ₛₗ[σ₁₂] M₂) (x : M) : (R ∙ x).map f = R₂ ∙ f x := by
  rw [map_span, Set.image_singleton]

/-- An injective semilinear endomorphism mapping a finite submodule `N` into itself maps `N` onto
itself. -/
theorem map_eq_self_of_finite {σ : R →+* R} [RingHomSurjective σ] (N : Submodule R M) [Finite N]
    {f : M →ₛₗ[σ] M} (hf : Function.Injective f) (hN : N.map f ≤ N) : N.map f = N := by
  refine hN.antisymm fun y hy ↦ ?_
  have hinj : Function.Injective (fun x : N ↦ (⟨f x.val, hN (mem_map_of_mem x.property)⟩ : N)) :=
    fun x₁ x₂ h ↦ Subtype.ext (hf (congrArg Subtype.val h))
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hinj ⟨y, hy⟩
  exact ⟨x.val, x.property, congrArg Subtype.val hx⟩

/-- The inverse of `Submodule.mapIic` takes the inverse image along the inclusion.  This is the
`symm`-side counterpart of Mathlib's `Submodule.coe_mapIic_apply`.

This is not a simp lemma: unfolding the inverse prevents simplification by the order
isomorphism's round-trip laws. -/
theorem mapIic_symm_apply (p : Submodule R M) (N : Set.Iic p) :
    p.mapIic.symm N = (N : Submodule R M).comap p.subtype :=
  rfl

/-- A submodule of `P` is an atom precisely when its image in the ambient module is an atom. -/
@[simp]
theorem isAtom_map_subtype_iff {P : Submodule R M} (W : Submodule R P) :
    IsAtom (W.map P.subtype) ↔ IsAtom W := by
  rw [← coe_mapIic_apply, ← P.mapIic.isAtom_iff W]
  exact ⟨fun h ↦ h.Iic (P.mapIic W).property, IsAtom.of_isAtom_coe_Iic⟩

section Equiv

variable {τ₁₂ : R →+* R₂} {τ₂₁ : R₂ →+* R} [RingHomInvPair τ₁₂ τ₂₁] [RingHomInvPair τ₂₁ τ₁₂]

/-- A semilinear equivalence `e` carries `p` onto `q` exactly when `e x ∈ q ↔ x ∈ p` for
every `x`. -/
theorem map_equiv_eq_iff {e : M ≃ₛₗ[τ₁₂] M₂} {p : Submodule R M} {q : Submodule R₂ M₂} :
    p.map (e : M →ₛₗ[τ₁₂] M₂) = q ↔ ∀ x, e x ∈ q ↔ x ∈ p := by
  rw [SetLike.ext_iff, e.surjective.forall]
  simp only [mem_map_equiv, LinearEquiv.symm_apply_apply]
  exact forall_congr' fun _ ↦ Iff.comm

/-- A semilinear equivalence identifies two submodules precisely when it and its inverse
preserve membership in the respective submodules. -/
theorem map_equiv_eq_iff_mapsTo (e : M ≃ₛₗ[τ₁₂] M₂) (p : Submodule R M) (q : Submodule R₂ M₂) :
    p.map (e : M →ₛₗ[τ₁₂] M₂) = q ↔
      (∀ v ∈ p, e v ∈ q) ∧ (∀ w ∈ q, e.symm w ∈ p) := by
  rw [le_antisymm_iff, map_le_iff_le_comap, map_equiv_eq_comap_symm]
  -- The two inclusions unfold to the membership implications by definition of comap.
  rfl

/-- A semilinear equivalence `e` restricted to submodules `p` and `q = e(p)` carries the trace
`W.comap p.subtype` of `W` in `p` onto the trace of `W' = e(W)` in `q`. -/
theorem _root_.LinearEquiv.map_comap_subtype_ofSubmodules (e : M ≃ₛₗ[τ₁₂] M₂)
    {p W : Submodule R M} {q W' : Submodule R₂ M₂} (hpq : p.map (e : M →ₛₗ[τ₁₂] M₂) = q)
    (hW : W.map (e : M →ₛₗ[τ₁₂] M₂) = W') :
    (W.comap p.subtype).map (e.ofSubmodules p q hpq : p →ₛₗ[τ₁₂] q) = W'.comap q.subtype := by
  ext v
  simp [← hW, map_equiv_eq_comap_symm]

/-- The restriction to `p` and `q` of the equivalence defined by a bijective semilinear map `f`
agrees with the restriction `f.restrict` of `f` to a map `p → q`. -/
theorem _root_.LinearEquiv.ofSubmodules_ofBijective_apply (f : M →ₛₗ[τ₁₂] M₂)
    (hf : Function.Bijective f) {p : Submodule R M} {q : Submodule R₂ M₂}
    (hpq : p.map (LinearEquiv.ofBijective f hf : M →ₛₗ[τ₁₂] M₂) = q) (hf' : ∀ x ∈ p, f x ∈ q)
    (x : p) : (LinearEquiv.ofBijective f hf).ofSubmodules p q hpq x = f.restrict hf' x :=
  Subtype.ext (by simp)

end Equiv

/-- Moving a submodule by `e₀` and then by `e₀.symm.trans e` is moving it by `e`. -/
theorem map_map_symm_trans {N P : Type*} [AddCommMonoid N] [Module R N] [AddCommMonoid P]
    [Module R P] (p : Submodule R M) (e₀ : M ≃ₗ[R] N) (e : M ≃ₗ[R] P) :
    (p.map (e₀ : M →ₗ[R] N)).map ((e₀.symm.trans e : N ≃ₗ[R] P) : N →ₗ[R] P) =
      p.map (e : M →ₗ[R] P) := by
  rw [← map_comp]
  congr 1
  ext
  simp

/-- Every `A`-linear map sends `I • ⊤` into `I • ⊤` for any `k`-submodule `I` of `A`. -/
theorem map_mem_smul_top {k : Type*} {A : Type*} [Semiring k] [Semiring A] [Module k A]
    {M : Type*} [AddCommMonoid M] [Module k M] [Module A M] [IsScalarTower k A M]
    {N : Type*} [AddCommMonoid N] [Module k N] [Module A N] [IsScalarTower k A N]
    (I : Submodule k A) (g : M →ₗ[A] N) {x : M} (hx : x ∈ I • (⊤ : Submodule k M)) :
    g x ∈ I • (⊤ : Submodule k N) := by
  refine Submodule.smul_induction_on hx (fun a ha y _ ↦ ?_) (fun _ _ hx hy ↦ ?_)
  · rw [g.map_smul]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  · rw [map_add]
    exact add_mem hx hy

/-- For an `S`-submodule `W` and an `R`-submodule `P`, viewing `W` as an `R`-submodule,
`P ⊓ W` is the image of the pullback of `P` along the inclusion of `W`. -/
theorem inf_restrictScalars_eq_map_comap {R S M : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [Module R M] [Module S M] [SMul R S] [IsScalarTower R S M]
    (P : Submodule R M) (W : Submodule S M) :
    P ⊓ W.restrictScalars R =
      (P.comap (W.subtype.restrictScalars R)).map (W.subtype.restrictScalars R) := by
  rw [map_comap_eq, LinearMap.range_restrictScalars, range_subtype, inf_comm]

end Submodule

namespace LinearMap

/-- For a semilinear map over a surjective scalar homomorphism, restricting to a submodule
and then including its image in the target agrees with precomposing by the submodule inclusion. -/
theorem subtype_comp_submoduleMap {R S M N : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]
    {σ : R →+* S} [RingHomSurjective σ] (f : M →ₛₗ[σ] N) (p : Submodule R M) :
    (p.map f).subtype.comp (f.submoduleMap p) = f.comp p.subtype := by
  ext x
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.submoduleMap_coe_apply]

section Correspondence

variable {A B V W : Type*} [Semiring A] [Semiring B]
    [AddCommGroup V] [Module A V] [AddCommGroup W] [Module B W]
    {σ : A →+* B} [RingHomSurjective σ]

/-- Inverse image along a surjective semilinear map identifies submodules of the target with
submodules of the source containing the kernel. -/
def submoduleComapOrderIsoOfSurjective (f : V →ₛₗ[σ] W) (hf : Function.Surjective f) :
    Submodule B W ≃o Set.Ici (LinearMap.ker f) where
  toFun Q := ⟨Q.comap f, f.ker_le_comap⟩
  invFun P := P.val.map f
  left_inv Q := Submodule.map_comap_eq_of_surjective hf Q
  right_inv P := Subtype.ext (Submodule.comap_map_eq_self P.property)
  map_rel_iff' := Submodule.comap_le_comap_iff_of_surjective hf

/-- The correspondence along a surjection takes inverse images. -/
@[simp]
theorem coe_submoduleComapOrderIsoOfSurjective (f : V →ₛₗ[σ] W) (hf : Function.Surjective f)
    (Q : Submodule B W) :
    (submoduleComapOrderIsoOfSurjective f hf Q : Submodule A V) = Q.comap f :=
  (rfl)

/-- The inverse correspondence along a surjection takes images. -/
@[simp]
theorem submoduleComapOrderIsoOfSurjective_symm_apply (f : V →ₛₗ[σ] W) (hf : Function.Surjective f)
    (P : Set.Ici (LinearMap.ker f)) :
    (submoduleComapOrderIsoOfSurjective f hf).symm P = P.val.map f :=
  (rfl)

/-- Every proper submodule of the range lies in a maximal submodule if the same is
true of the source. The range is a quotient via the surjective range restriction. -/
theorem isCoatomic_submodule_range {S N : Type*} [Semiring S] [AddCommGroup N] [Module S N]
    {τ : A →+* S} [RingHomSurjective τ] [IsCoatomic (Submodule A V)] (f : V →ₛₗ[τ] N) :
    IsCoatomic (Submodule S (LinearMap.range f)) := by
  -- Over a semiring the range inherits additive inverses from the image of the additive map.
  let : AddCommGroup (LinearMap.range f) := inferInstanceAs (AddCommGroup f.toAddMonoidHom.range)
  exact (f.rangeRestrict.submoduleComapOrderIsoOfSurjective
    f.surjective_rangeRestrict).isCoatomic_iff.mpr inferInstance

/-- Inverse image along a semilinear map preserves the binary supremum of two submodules, provided
one of them lies in its range. This is the submodule form of `Subgroup.comap_sup_eq_of_le_range`,
which needs both in the range. -/
theorem _root_.Submodule.comap_sup_eq_of_le_range {f : V →ₛₗ[σ] W} {p : Submodule B W}
    (hp : p ≤ LinearMap.range f) (q : Submodule B W) :
    (p ⊔ q).comap f = p.comap f ⊔ q.comap f := by
  refine le_antisymm (fun x hx ↦ ?_) (sup_le (Submodule.comap_mono le_sup_left)
    (Submodule.comap_mono le_sup_right))
  -- Write `f x = a + b` and lift `a` to `y`; then `x = y + (x - y)` with `f (x - y) = b`.
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 hx)
  obtain ⟨y, rfl⟩ := hp ha
  refine Submodule.mem_sup.2 ⟨y, ha, x - y, ?_, add_sub_cancel _ _⟩
  rwa [Submodule.mem_comap, map_sub, ← hab, add_sub_cancel_left]

/-- Inverse image along a surjective semilinear map preserves binary suprema. This is the
surjective counterpart of `Submodule.comap_sup_of_injective`. -/
theorem _root_.Submodule.comap_sup_of_surjective {f : V →ₛₗ[σ] W} (hf : Function.Surjective f)
    (p q : Submodule B W) : (p ⊔ q).comap f = p.comap f ⊔ q.comap f :=
  Submodule.comap_sup_eq_of_le_range (range_eq_top.2 hf ▸ le_top) q

/-- Along a surjective semilinear map, the inverse images of two submodules span the source exactly
when the two submodules span the target. -/
theorem _root_.Submodule.comap_sup_eq_top_iff_of_surjective {f : V →ₛₗ[σ] W}
    (hf : Function.Surjective f) (p q : Submodule B W) :
    p.comap f ⊔ q.comap f = ⊤ ↔ p ⊔ q = ⊤ := by
  rw [← Submodule.comap_sup_of_surjective hf, ← Submodule.comap_top f,
    (Submodule.comap_injective_of_surjective hf).eq_iff]

end Correspondence

variable {R R₂ M M₂ : Type*} [Semiring R] [Semiring R₂]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid M₂] [Module R₂ M₂]
variable {σ₁₂ : R →+* R₂} [RingHomSurjective σ₁₂]

/-- **A linear map carries a spanning finite family of submodules to a family spanning its
range**: the images of the members of a finite family with supremum `⊤` have supremum
`LinearMap.range f`. -/
theorem sup_image_map_eq_range_of_sup_eq_top [DecidableEq (Submodule R₂ M₂)]
    (f : M →ₛₗ[σ₁₂] M₂) {s : Finset (Submodule R M)} (hs : s.sup _root_.id = ⊤) :
    (s.image (Submodule.map f)).sup _root_.id = LinearMap.range f := by
  rw [Finset.sup_image]
  simpa only [Function.comp_def, id_eq, Finset.sup_eq_iSup, Submodule.map_iSup,
    Submodule.map_top] using congrArg (Submodule.map f) hs

/-- **An injective linear map preserves independence of a finite family of submodules**: the images
of the members are again independent. -/
theorem supIndep_image_map [DecidableEq (Submodule R₂ M₂)] (f : M →ₛₗ[σ₁₂] M₂)
    (hf : Function.Injective f) {s : Finset (Submodule R M)} (hs : s.SupIndep _root_.id) :
    (s.image (Submodule.map f)).SupIndep _root_.id := by
  refine Finset.SupIndep.image fun t hts P hP hPt ↦ ?_
  simpa only [Function.comp_def, id_eq, Finset.sup_eq_iSup, Submodule.map_iSup] using
    Submodule.disjoint_map hf (hs hts hP hPt)

/-- An injective linear map carries the trace of `A` in `B` onto the trace of `A.map f` in
`B.map f`, so it descends to the subquotients. -/
@[simp]
theorem map_equivMapOfInjective_comap_subtype {N : Type*} [AddCommMonoid N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Injective f) (A B : Submodule R M) :
    Submodule.map (B.equivMapOfInjective f hf : ↥B →ₗ[R] ↥(B.map f))
        (Submodule.comap B.subtype A) =
      Submodule.comap (B.map f).subtype (A.map f) := by
  refine Submodule.map_injective_of_injective (B.map f).injective_subtype ?_
  have hcomp : (B.map f).subtype ∘ₗ (B.equivMapOfInjective f hf : ↥B →ₗ[R] ↥(B.map f)) =
      f ∘ₗ B.subtype :=
    LinearMap.ext fun x => Submodule.coe_equivMapOfInjective_apply f hf B x
  rw [← Submodule.map_comp, hcomp, Submodule.map_comp, Submodule.map_comap_subtype,
    Submodule.map_comap_subtype, Submodule.map_inf f hf]

/-- The line spanned by an eigenvector `v` of `f` for a unit eigenvalue `c` is `f`-invariant. -/
theorem map_span_singleton_of_apply_eq_smul (f : M →ₗ[R] M) {c : R} (hc : IsUnit c) {v : M}
    (hv : f v = c • v) : (R ∙ v).map f = R ∙ v := by
  rw [Submodule.map_span_singleton, hv, Submodule.span_singleton_smul_eq hc]

omit [RingHomSurjective σ₁₂] in
/-- The restriction of a semilinear map to submodules `p` and `q` is bijective if and only if the
map is a bijection from `p` to `q`. -/
theorem bijective_restrict_iff {f : M →ₛₗ[σ₁₂] M₂} {p : Submodule R M} {q : Submodule R₂ M₂}
    (h : ∀ x ∈ p, f x ∈ q) : Function.Bijective (f.restrict h) ↔ Set.BijOn f p q := by
  have hf : Set.MapsTo f p q := h
  have hr : ⇑(f.restrict h) = hf.restrict f p q := funext fun _ ↦ Subtype.ext (by simp)
  rw [hr, Function.Bijective, hf.restrict_inj, hf.restrict_surjective_iff]
  exact ⟨fun ⟨hi, hs⟩ ↦ ⟨hf, hi, hs⟩, fun h ↦ h.2⟩

end LinearMap

namespace Submodule

/-- Pulling a submodule back along `g` and then along a right inverse `f` of `g` gives it back.
The scalar homomorphisms of `f` and `g` need not form a `RingHomInvPair`, so `g ∘ f` need not be a
semilinear map to which `Submodule.comap_comp` and `Submodule.comap_id` apply. -/
theorem comap_comap_of_leftInverse {R R₂ M M₂ : Type*} [Semiring R] [Semiring R₂]
    [AddCommMonoid M] [AddCommMonoid M₂] [Module R M] [Module R₂ M₂] {σ : R →+* R₂}
    {τ : R₂ →+* R} {f : M →ₛₗ[σ] M₂} {g : M₂ →ₛₗ[τ] M} (h : Function.LeftInverse g f)
    (P : Submodule R M) : (P.comap g).comap f = P := by
  ext x
  rw [mem_comap, mem_comap, h x]

/-- Functoriality of `Submodule.comap` along intertwined semilinear maps: if `Q ≤ Q'.comap g` and
`g` intertwines `η` with `η'` via `f`, then `f` maps `Q.comap η` into `Q'.comap η'`. -/
theorem map_comap_le_comap_of_intertwine {R₁ R₂ R₃ R₄ X Y X' Y' : Type*}
    [Semiring R₁] [Semiring R₂] [Semiring R₃] [Semiring R₄]
    [AddCommMonoid X] [Module R₁ X] [AddCommMonoid Y] [Module R₂ Y]
    [AddCommMonoid X'] [Module R₃ X'] [AddCommMonoid Y'] [Module R₄ Y']
    {τ : R₁ →+* R₂} {τ' : R₃ →+* R₄} {σ₁ : R₁ →+* R₃} {σ₂ : R₂ →+* R₄}
    [RingHomSurjective σ₁]
    {Q : Submodule R₂ Y} {Q' : Submodule R₄ Y'}
    {η : X →ₛₗ[τ] Y} {η' : X' →ₛₗ[τ'] Y'} {f : X →ₛₗ[σ₁] X'} {g : Y →ₛₗ[σ₂] Y'}
    (hQ : Q ≤ Q'.comap g) (hη : ∀ x, g (η x) = η' (f x)) :
    (Q.comap η).map f ≤ Q'.comap η' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [Submodule.mem_comap, ← hη]
  exact hQ hx

/-- If semilinear maps `f` and `g` intertwine the families `η` and `η'`, and `f` carries `P` into
`P'`, then `g` carries the sum of the images of `P` under the `η j` into the sum of the images of
`P'` under the `η' j`. -/
theorem iSup_map_le_comap_iSup_map {R₁ R₂ R₃ R₄ X Y X' Y' : Type*} {J : Sort*}
    [Semiring R₁] [Semiring R₂] [Semiring R₃] [Semiring R₄]
    [AddCommMonoid X] [Module R₁ X] [AddCommMonoid Y] [Module R₂ Y]
    [AddCommMonoid X'] [Module R₃ X'] [AddCommMonoid Y'] [Module R₄ Y']
    {τ : J → R₁ →+* R₂} {τ' : J → R₃ →+* R₄} {σ₁ : R₁ →+* R₃} {σ₂ : R₂ →+* R₄}
    [∀ j, RingHomSurjective (τ j)] [∀ j, RingHomSurjective (τ' j)]
    {P : Submodule R₁ X} {P' : Submodule R₃ X'}
    {η : ∀ j, X →ₛₗ[τ j] Y} {η' : ∀ j, X' →ₛₗ[τ' j] Y'} {f : X →ₛₗ[σ₁] X'} {g : Y →ₛₗ[σ₂] Y'}
    (hP : P ≤ P'.comap f) (hη : ∀ j x, η' j (f x) = g (η j x)) :
    ⨆ j, P.map (η j) ≤ (⨆ j, P'.map (η' j)).comap g := by
  refine iSup_le fun j ↦ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mem_iSup_of_mem j ⟨f x, hP hx, hη j x⟩

/-- An injective map that sends `L` into `L'` and `0` to `0` sends the nonzero elements of `L` to
nonzero elements of `L'`. -/
theorem mapsTo_ne_zero_of_injective {K K' M M' F : Type*} [Semiring K] [Semiring K']
    [AddCommMonoid M] [AddCommMonoid M'] [Module K M] [Module K' M'] [FunLike F M M']
    [ZeroHomClass F M M'] {L : Submodule K M} {L' : Submodule K' M'} {f : F}
    (hf : Function.Injective f) (h : ∀ x ∈ L, f x ∈ L') :
    Set.MapsTo f {x | x ∈ L ∧ x ≠ 0} {y | y ∈ L' ∧ y ≠ 0} :=
  fun x hx ↦ ⟨h x hx.1, (map_ne_zero_iff f hf).mpr hx.2⟩

/-- A map that acts on a submodule `L` of a torsion-free module by a nonzero scalar sends the
nonzero elements of `L` to nonzero elements of `L`. -/
theorem mapsTo_ne_zero_of_eq_smul {K V : Type*} [Semiring K] [IsCancelMulZero K] [AddCommMonoid V]
    [Module K V] [Module.IsTorsionFree K V] {L : Submodule K V} {f : V → V} {c : K}
    (hc : c ≠ 0) (h : ∀ x ∈ L, f x = c • x) :
    Set.MapsTo f {x | x ∈ L ∧ x ≠ 0} {x | x ∈ L ∧ x ≠ 0} := fun x hx ↦ by
  rw [Set.mem_ofPred_eq, h x hx.1]
  exact ⟨L.smul_mem c hx.1, smul_ne_zero hc hx.2⟩

end Submodule
