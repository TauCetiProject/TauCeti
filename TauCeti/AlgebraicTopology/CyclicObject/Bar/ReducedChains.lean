/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.CyclicObject.Bar.Weight
public import TauCeti.AlgebraicTopology.SimplicialObject.ReducedHomology
public import TauCeti.RingTheory.CyclicCohomology.PositiveFaceSum

/-!
# Reduced chains on the reduced cyclic bar construction

Let `P` be a monoid with zero and `k` a ring. The reduced chains of degree `n` on the reduced cyclic
bar construction `B^cy(P)` are the free `k`-module on the tuples `(x₀, …, xₙ)` of nonzero elements
of `P`. It is convenient to have a generator for every tuple, which is zero if some entry is. This
file gives the description of linear maps, of the differential and of the weight decomposition in
terms of these generators.

## Main definitions

* `TauCeti.reducedCyclicBar.reducedChains k X`: the complex of reduced chains of a simplicial
  pointed set `X`, and `TauCeti.reducedCyclicBar.chainComplex k P`: that of `B^cy(P)`.
* `TauCeti.reducedCyclicBar.chainMk k x`: the generator of a tuple `x`.
* `TauCeti.reducedCyclicBar.chainCons k y R`: the generator of the tuple with first entry `y`,
  followed by the entries of `R`.
* `TauCeti.reducedCyclicBar.chainDesc`: the linear map with given values on tuples.
* `TauCeti.reducedCyclicBar.weightChains k w m n`: the chains of weight `m`.
* `TauCeti.reducedCyclicBar.weightPartChainι`, `TauCeti.reducedCyclicBar.weightPartChainπ`: the
  inclusion of the chains of the weight part `B^cy(P; m)` and its retraction.

## Main results

* `TauCeti.reducedCyclicBar.d_chainMk`, `TauCeti.reducedCyclicBar.d_chainCons`: the differential.
* `TauCeti.reducedCyclicBar.range_weightPartChainι`: the chains of the weight part are those of
  weight `m`.
-/

public section

noncomputable section

open CategoryTheory Opposite Simplicial ModuleCat

universe u v

namespace TauCeti.reducedCyclicBar

variable (k : Type u) [Ring k]

/-- The complex of reduced chains of a simplicial pointed set, with coefficients in `k`. Its
homology is `CategoryTheory.SimplicialObject.reducedHomology`. -/
abbrev reducedChains : SimplicialObject Pointed.{u} ⥤ ChainComplex (ModuleCat.{u} k) ℕ :=
  (SimplicialObject.whiskering _ _).obj (reducedFree k) ⋙
    AlgebraicTopology.alternatingFaceMapComplex _

variable (P : Type u) [MonoidWithZero P]

/-- The complex of reduced chains of the reduced cyclic bar construction of `P`. -/
abbrev chainComplex : ChainComplex (ModuleCat.{u} k) ℕ :=
  (reducedChains k).obj ((ConnesCyclicObject.toSimplicial _).obj (reducedCyclicBar P))

variable {P} {n : ℕ}

/-- The generator of a tuple in the reduced chains of `B^cy(P)`. It is zero if some entry of the
tuple is zero. -/
def chainMk (x : Fin (n + 1) → P) : (chainComplex k P).X n :=
  reducedFreeMk (R := k) (X := (reducedCyclicBar P).obj (op (.mk n))) (mk (a := .mk n) x)

/-- The generator of the tuple with first entry `y`, followed by the entries of `R`. -/
abbrev chainCons (y : P) (R : Fin n → P) : (chainComplex k P).X n :=
  chainMk k (Fin.cons y R)

variable {k}

/-- The generator of a tuple with a zero entry is zero. -/
lemma chainMk_eq_zero {x : Fin (n + 1) → P} (i : Fin (n + 1)) (h : x i = 0) : chainMk k x = 0 :=
  (congrArg reducedFreeMk ((mk_eq_point_iff (a := .mk n)).2 ⟨i, h⟩)).trans reducedFreeMk_point

@[simp]
lemma chainCons_zero (R : Fin n → P) : chainCons k 0 R = 0 :=
  chainMk_eq_zero 0 rfl

@[simp]
lemma chainCons_cons_zero (y : P) (R : Fin n → P) :
    chainCons k y (Fin.cons 0 R : Fin (n + 1) → P) = 0 :=
  chainMk_eq_zero 1 rfl

@[simp]
lemma chainCons_cons_cons_zero (y u : P) (R : Fin n → P) :
    chainCons k y (Fin.cons u (Fin.cons 0 R : Fin (n + 1) → P) : Fin (n + 2) → P) = 0 :=
  chainMk_eq_zero 2 rfl

section Desc

variable {M : Type u} [AddCommGroup M] [Module k M]

/-- Linear maps out of the reduced chains of `B^cy(P)` agree if they agree on the generators. -/
lemma chain_hom_ext {f g : (chainComplex k P).X n →ₗ[k] M}
    (h : ∀ x, f (chainMk k x) = g (chainMk k x)) : f = g :=
  congrArg ModuleCat.Hom.hom (reducedFree_hom_ext (X := (reducedCyclicBar P).obj (op (.mk n)))
    (f := ofHom f) (g := ofHom g) (mk_surjective.forall.2 h))

/-- The linear map out of the reduced chains of `B^cy(P)` with given values on the generators, for a
function on tuples which vanishes if some entry does. -/
def chainDesc (f : (Fin (n + 1) → P) → M) (hf : ∀ x i, x i = 0 → f x = 0) :
    (chainComplex k P).X n →ₗ[k] M :=
  (reducedFreeDesc (X := (reducedCyclicBar P).obj (op (.mk n))) (M := .of k M)
    ((objIso (op (.mk n))).hom ≫ Pointed.smashPow.lift (X := Pointed.of (0 : P)) f hf)).hom

lemma chainDesc_mk (f : (Fin (n + 1) → P) → M) (hf : ∀ x i, x i = 0 → f x = 0)
    (x : Fin (n + 1) → P) : chainDesc f hf (chainMk k x) = f x :=
  (reducedFreeDesc_mk _ _).trans <|
    (congrArg (Pointed.smashPow.lift (X := Pointed.of (0 : P)) (W := (forgetToPointed k).obj
      (.of k M)) f hf).toFun (objIso_hom_mk (a := .mk n) x)).trans <|
    Pointed.smashPow.lift_mk (X := Pointed.of (0 : P)) (W := (forgetToPointed k).obj (.of k M))
      f hf x

end Desc

/-! ### The differential -/

/-- The faces of the generator of a tuple are those of its Hochschild faces. -/
lemma δ_chainMk (i : Fin (n + 2)) (x : Fin (n + 2) → P) :
    (SimplicialObject.δ (X := (ConnesCyclicObject.toSimplicial _).obj (reducedCyclicBar P) ⋙
      reducedFree k) i).hom (chainMk k x) = chainMk k (hochschildFace i x) :=
  (reducedFree_map_mk _ _).trans (congrArg _ (map_δ_mk i x))

/-- The degeneracies of the generator of a tuple insert an entry `1`. -/
lemma σ_chainMk (i : Fin (n + 1)) (x : Fin (n + 1) → P) :
    (SimplicialObject.σ (X := (ConnesCyclicObject.toSimplicial _).obj (reducedCyclicBar P) ⋙
      reducedFree k) i).hom (chainMk k x) = chainMk k (i.succ.insertNth 1 x) :=
  (reducedFree_map_mk _ _).trans (congrArg _ (map_σ_mk i x))

/-- The differential of the generator of a tuple is the alternating sum of its Hochschild faces. -/
lemma d_chainMk (x : Fin (n + 2) → P) :
    (chainComplex k P).d (n + 1) n (chainMk k x) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • chainMk k (hochschildFace i x) := by
  have h : (chainComplex k P).d (n + 1) n = AlgebraicTopology.AlternatingFaceMapComplex.objD
      ((ConnesCyclicObject.toSimplicial _).obj (reducedCyclicBar P) ⋙ reducedFree k) n :=
    AlgebraicTopology.alternatingFaceMapComplex_obj_d _ n
  rw [h, AlgebraicTopology.AlternatingFaceMapComplex.objD]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg _ (δ_chainMk i x)

/-- The differential of the generator of `(y, u, R)` in terms of its zeroth face `(y u, R)`. -/
lemma d_chainCons (y u : P) (R : Fin n → P) :
    (chainComplex k P).d (n + 1) n (chainCons k y (Fin.cons u R)) =
      chainCons k (y * u) R - positiveFaceSum (chainCons k) y (Fin.cons u R) :=
  (d_chainMk _).trans (sum_neg_one_pow_smul_hochschildFace_cons_cons (chainMk k) y u R)

/-! ### Weights -/

section Weight

variable {W : Type v} [AddCommMonoid W] (w : PointedMonoidWeight P W) (m : W)

variable (k n) in
/-- The reduced chains of degree `n` and weight `m`: the span of the tuples of total weight `m`. -/
def weightChains : Submodule k ((chainComplex k P).X n) :=
  Submodule.span k (chainMk k '' {x | ∑ i, w (x i) = m})

variable {w m} in
/-- The generator of a tuple of total weight `m` has weight `m`. -/
lemma chainMk_mem_weightChains {x : Fin (n + 1) → P} (h : (∀ i, x i ≠ 0) → ∑ i, w (x i) = m) :
    chainMk k x ∈ weightChains k n w m := by
  by_cases hx : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := hx
    rw [chainMk_eq_zero i hi]
    exact zero_mem _
  · exact Submodule.subset_span ⟨x, h (not_exists.1 hx), rfl⟩

variable {w m} in
/-- The chains of weight `m` lie in a submodule if the generators of the tuples of nonzero elements
of total weight `m` do. -/
lemma weightChains_le_iff {Z : Submodule k ((chainComplex k P).X n)} :
    weightChains k n w m ≤ Z ↔
      ∀ x : Fin (n + 1) → P, (∀ i, x i ≠ 0) → ∑ i, w (x i) = m → chainMk k x ∈ Z := by
  refine ⟨fun h x _ hx ↦ h (chainMk_mem_weightChains fun _ ↦ hx), fun h ↦ Submodule.span_le.2 ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases h₀ : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := h₀
    rw [chainMk_eq_zero i hi]
    exact zero_mem _
  · exact h x (not_exists.1 h₀) hx

variable (k)

/-- The inclusion of the reduced chains of the weight part `B^cy(P; m)` into those of `B^cy(P)`. -/
abbrev weightPartChainι :
    (reducedChains k).obj ((ConnesCyclicObject.toSimplicial _).obj (weightPart w m)) ⟶
      chainComplex k P :=
  (reducedChains k).map ((ConnesCyclicObject.toSimplicial _).map (weightPartι w m))

/-- The projection of the reduced chains of `B^cy(P)` onto those of the weight part `B^cy(P; m)`. -/
def weightPartChainπ :
    chainComplex k P ⟶
      (reducedChains k).obj ((ConnesCyclicObject.toSimplicial _).obj (weightPart w m)) :=
  (reducedChains k).map ((ConnesCyclicObject.toSimplicial _).map (Pointed.wedgeSummandπ _ _ m))

/-- The projection onto the chains of a weight part is a retraction of the inclusion. -/
@[reassoc]
lemma weightPartChainι_comp_weightPartChainπ :
    weightPartChainι k w m ≫ weightPartChainπ k w m = 𝟙 _ := by
  rw [weightPartChainπ, weightPartChainι, ← Functor.map_comp, ← Functor.map_comp,
    Pointed.wedgeSummandι_comp_wedgeSummandπ, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]

/-- The reduced chains of the weight part `B^cy(P; m)` are the reduced chains of weight `m`. -/
lemma range_weightPartChainι (n : ℕ) :
    LinearMap.range ((weightPartChainι k w m).f n).hom = weightChains k n w m := by
  -- The chains of degree `n` are the reduced free modules on the simplices by definition.
  have h : LinearMap.range ((weightPartChainι k w m).f n).hom = Submodule.span k
      (M := (chainComplex k P).X n) (reducedFreeMk (R := k)
        (X := (reducedCyclicBar P).obj (op (.mk n))) ''
          Set.range ((weightPartι w m).app (op (.mk n))).toFun) :=
    range_reducedFree_map k ((weightPartι w m).app (op (.mk n)))
  rw [h]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := mk_surjective (a := .mk n) y
    exact chainMk_mem_weightChains fun hx ↦
      ((mk_mem_range_weightPartι_iff w m).1 hy).resolve_left (not_exists.2 hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact Submodule.subset_span
      ⟨_, (mk_mem_range_weightPartι_iff (a := .mk n) w m).2 (.inr hx), rfl⟩

/-- The projection onto the chains of a weight part is a retraction of the inclusion, on elements.
-/
lemma weightPartChainπ_weightPartChainι (n : ℕ)
    (z : ((reducedChains k).obj
      ((ConnesCyclicObject.toSimplicial _).obj (weightPart w m))).X n) :
    (weightPartChainπ k w m).f n ((weightPartChainι k w m).f n z) = z :=
  ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (weightPartChainι_comp_weightPartChainπ k w m) n) z

/-- The chains of the weight part `B^cy(P; m)` have weight `m`. -/
lemma weightPartChainι_mem_weightChains (n : ℕ)
    (z : ((reducedChains k).obj
      ((ConnesCyclicObject.toSimplicial _).obj (weightPart w m))).X n) :
    (weightPartChainι k w m).f n z ∈ weightChains k n w m :=
  (range_weightPartChainι k w m n).le ⟨z, rfl⟩

section Homology

variable {k w m} {N : Type u} [AddCommGroup N] [Module k N]
  (φ : (chainComplex k P).X n →ₗ[k] N) (Z : Submodule k N)
  (hφ : ∀ y ∈ weightChains k (n + 1) w m, φ ((chainComplex k P).d (n + 1) n y) = 0)
  (hZ : ∀ a, a ∈ Z ↔ ∃ z ∈ weightChains k n w m,
    (chainComplex k P).d n ((ComplexShape.down ℕ).next n) z = 0 ∧ φ z = a)
  (hker : ∀ z ∈ weightChains k n w m,
    (chainComplex k P).d n ((ComplexShape.down ℕ).next n) z = 0 → φ z = 0 →
      ∃ y, (chainComplex k P).d (n + 1) n y = z)

/-- **The homology of a weight part from a linear map on chains.** Let `φ` be a linear map on the
reduced chains of degree `n` of `B^cy(P)` which vanishes on the boundaries of weight `m`, such that
every cycle of weight `m` in its kernel is a boundary. Then the reduced homology of the weight part
`B^cy(P; m)` in degree `n` is the module of the values of `φ` on cycles of weight `m`, by the
equivalence which sends the class of a cycle to its value under `φ`. -/
def weightPartHomologyEquiv :
    (SimplicialObject.reducedHomology k n).obj
      ((ConnesCyclicObject.toSimplicial _).obj (weightPart w m)) ≃ₗ[k] Z :=
  HomologicalComplex.homologyLinearEquivOfSurjective _ rfl (ChainComplex.prev ℕ n)
    (LinearMap.codRestrict Z (φ ∘ₗ ((weightPartChainι k w m).f n).hom ∘ₗ Submodule.subtype _)
      fun z ↦ (hZ _).2 ⟨_, weightPartChainι_mem_weightChains k w m n z,
        (weightPartChainι k w m).d_apply_eq_zero_of_d_apply_eq_zero _ _ _ z.property, rfl⟩)
    (fun ⟨a, ha⟩ ↦ by
      obtain ⟨z, hz, hd, rfl⟩ := (hZ a).1 ha
      obtain ⟨z, rfl⟩ := (range_weightPartChainι k w m n).ge hz
      refine ⟨⟨z, LinearMap.mem_ker.2 ?_⟩, Subtype.ext rfl⟩
      exact (weightPartChainπ_weightPartChainι k w m _ _).symm.trans <|
        (congrArg _ (((weightPartChainι k w m).comm_apply _ _ z).symm.trans hd)).trans
          (map_zero _))
    fun z ↦ by
      refine Subtype.ext_iff.trans ⟨fun h ↦ ?_, ?_⟩
      · obtain ⟨y, hy⟩ := hker _ (weightPartChainι_mem_weightChains k w m n z)
          ((weightPartChainι k w m).d_apply_eq_zero_of_d_apply_eq_zero _ _ _ z.property) h
        refine ⟨(weightPartChainπ k w m).f (n + 1) y, ?_⟩
        exact ((weightPartChainπ k w m).comm_apply _ _ y).trans
          ((congrArg _ hy).trans (weightPartChainπ_weightPartChainι k w m n z))
      · rintro ⟨y, hy⟩
        refine (congrArg (fun z ↦ φ ((weightPartChainι k w m).f n z)) hy.symm).trans ?_
        exact (congrArg φ ((weightPartChainι k w m).comm_apply _ _ y)).symm.trans
          (hφ _ (weightPartChainι_mem_weightChains k w m (n + 1) y))

/-- The equivalence `weightPartHomologyEquiv` sends the class of a cycle to its value under the
given linear map. -/
lemma coe_weightPartHomologyEquiv_moduleCatKerHomologyClass
    (z : LinearMap.ker (((reducedChains k).obj
      ((ConnesCyclicObject.toSimplicial _).obj (weightPart w m))).d n
        ((ComplexShape.down ℕ).next n)).hom) :
    (weightPartHomologyEquiv φ Z hφ hZ hker (HomologicalComplex.moduleCatKerHomologyClass _ rfl z) :
      N) = φ ((weightPartChainι k w m).f n z) :=
  congrArg Subtype.val
    (HomologicalComplex.homologyLinearEquivOfSurjective_moduleCatKerHomologyClass ..)

/-- If every cycle of weight `m` is a boundary, then the reduced homology of the weight part
`B^cy(P; m)` vanishes. -/
lemma isZero_reducedHomology_weightPart
    (h : ∀ z ∈ weightChains k n w m, (chainComplex k P).d n ((ComplexShape.down ℕ).next n) z = 0 →
      ∃ y, (chainComplex k P).d (n + 1) n y = z) :
    Limits.IsZero ((SimplicialObject.reducedHomology k n).obj
      ((ConnesCyclicObject.toSimplicial _).obj (weightPart w m))) :=
  ModuleCat.isZero_iff_subsingleton.2 <|
    (weightPartHomologyEquiv (N := k) 0 ⊥ (fun _ _ ↦ rfl) (fun _ ↦ ⟨fun ha ↦
      ⟨0, zero_mem _, map_zero _, ((Submodule.mem_bot k).1 ha).symm⟩, fun ⟨_, _, _, ha⟩ ↦
        (Submodule.mem_bot k).2 ha.symm⟩) fun z hz hd _ ↦ h z hz hd).toEquiv.subsingleton

end Homology

end Weight

end TauCeti.reducedCyclicBar
