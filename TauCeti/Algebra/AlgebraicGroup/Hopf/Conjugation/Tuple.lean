/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.RingTheory.PiTensorProduct.FiberwiseMul

/-!
# Simultaneous conjugation on finite tuples of points

Evaluation at tuples of points identifies the tuples with the algebra homomorphisms from the tensor
power (`TauCeti.HopfAlgebra.tupleEval_injective`, `TauCeti.HopfAlgebra.tupleEval_surjective`).
Evaluation on a universal tuple defines invariants for every finite index type. Reindexing
and multiplication of the last two entries induce pullbacks on the invariant algebras.

The group that conjugates can be different from the group of the tuples. For a homomorphism
`N → H` of affine groups, `BialgHom.tupleInvariantsAlong` is the algebra `O[H^ι]^N` of functions
that are invariant under conjugation by `N`. The main example is the identity component of `H`.
The algebra `tupleInvariants` is the case of the identity of `H`. The pullbacks
`reindexInvariants` and `mergeInvariants` are defined for all homomorphisms `N → H`.
-/

public section

noncomputable section

open Function PiTensorProduct TensorProduct WithConv

namespace TauCeti.HopfAlgebra

universe u v w x

variable {O : Type u} {C : Type v} [CommSemiring O] {S T : Type*} [CommSemiring S] [Algebra O S]
  [CommSemiring T] [Algebra O T] {n : ℕ}


variable {ι : Type w} {κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]

section Evaluation

section Semiring

variable [Semiring C] [Algebra O C]

/-- Evaluation of a function on `H^ι` at an `ι`-indexed tuple of points. -/
def tupleEval (x : ι → WithConv (C →ₐ[O] S)) : (⨂[O] _ : ι, C) →ₐ[O] S :=
  productMap fun i ↦ (x i).ofConv

omit [DecidableEq ι] in
/-- The evaluation at a tuple is the product map of its algebra maps. -/
theorem tupleEval_def (x : ι → WithConv (C →ₐ[O] S)) :
    tupleEval x = productMap fun i ↦ (x i).ofConv :=
  (rfl)

omit [DecidableEq ι] in
@[simp]
theorem tupleEval_tprod (x : ι → WithConv (C →ₐ[O] S)) (c : ι → C) :
    tupleEval x (tprod O c) = ∏ i, (x i).ofConv (c i) :=
  productMap_tprod _ _

/-- The evaluation at a tuple restricts to the point `x i` on the factor `i`. -/
@[simp]
theorem tupleEval_comp_singleAlgHom (x : ι → WithConv (C →ₐ[O] S)) (i : ι) :
    (tupleEval x).comp (singleAlgHom (R := O) (A := fun _ : ι ↦ C) i) = (x i).ofConv :=
  productMap_comp_singleAlgHom _ _

-- `simp↓` applies this lemma before `singleAlgHom` unfolds to a pure tensor.
@[simp↓]
theorem tupleEval_singleAlgHom (x : ι → WithConv (C →ₐ[O] S)) (i : ι) (c : C) :
    tupleEval x (singleAlgHom (R := O) (A := fun _ : ι ↦ C) i c) = (x i).ofConv c :=
  AlgHom.congr_fun (tupleEval_comp_singleAlgHom x i) c

/-- Each algebra map out of the tensor power is the evaluation at the tuple of its restrictions to
the factors. -/
@[simp]
theorem _root_.AlgHom.tupleEval_toConv_comp_singleAlgHom (p : (⨂[O] _ : ι, C) →ₐ[O] S) :
    tupleEval (fun i ↦ toConv (p.comp (singleAlgHom (R := O) (A := fun _ : ι ↦ C) i))) = p := by
  simp only [tupleEval_def, productMap_comp_singleAlgHom']

omit [DecidableEq ι] in
/-- The evaluation at a tuple of points determines the tuple. -/
theorem tupleEval_injective :
    Injective (tupleEval : (ι → WithConv (C →ₐ[O] S)) → (⨂[O] _ : ι, C) →ₐ[O] S) :=
  fun x y h ↦ funext fun i ↦ WithConv.ofConv_injective <| by
    classical
    rw [← tupleEval_comp_singleAlgHom x i, h, tupleEval_comp_singleAlgHom]

omit [DecidableEq ι] in
/-- Each algebra homomorphism from the tensor power is the evaluation at a tuple of points. -/
theorem tupleEval_surjective :
    Surjective (tupleEval : (ι → WithConv (C →ₐ[O] S)) → (⨂[O] _ : ι, C) →ₐ[O] S) :=
  fun p ↦ by
    classical
    exact ⟨_, p.tupleEval_toConv_comp_singleAlgHom⟩

variable (O C ι) in
/-- The universal `ι`-tuple of points of `H`, with values in the coordinate algebra of `H^ι`. -/
def univTuple (i : ι) : WithConv (C →ₐ[O] ⨂[O] _ : ι, C) :=
  toConv (singleAlgHom (R := O) (A := fun _ : ι ↦ C) i)

omit [Fintype ι] in
/-- The algebra map of the universal point `i` is the inclusion of the factor `i`. -/
theorem univTuple_ofConv (i : ι) :
    (univTuple O C ι i).ofConv = singleAlgHom (R := O) (A := fun _ : ι ↦ C) i :=
  (rfl)

/-- The value of the universal tuple at a tuple is this tuple, for the algebra maps. -/
@[simp]
theorem tupleEval_comp_univTuple (x : ι → WithConv (C →ₐ[O] S)) (i : ι) :
    (tupleEval x).comp (univTuple O C ι i).ofConv = (x i).ofConv := by
  rw [univTuple_ofConv, tupleEval_comp_singleAlgHom]

end Semiring

section Bialgebra

variable [Semiring C] [Bialgebra O C]

omit [DecidableEq ι] in
/-- A map of coefficient algebras takes the value at a tuple to the value at the image tuple. -/
theorem comp_tupleEval (φ : S →ₐ[O] T) (x : ι → WithConv (C →ₐ[O] S)) :
    φ.comp (tupleEval x) = tupleEval fun i ↦ AlgHom.mapValue φ (x i) := by
  simp only [tupleEval, comp_productMap, AlgHom.mapValue_apply, WithConv.ofConv_toConv]

omit [DecidableEq ι] in
theorem map_tupleEval (φ : S →ₐ[O] T) (x : ι → WithConv (C →ₐ[O] S)) (f : ⨂[O] _ : ι, C) :
    φ (tupleEval x f) = tupleEval (fun i ↦ AlgHom.mapValue φ (x i)) f :=
  AlgHom.congr_fun (comp_tupleEval φ x) f

end Bialgebra

section CommSemiring

variable [CommSemiring C] [Algebra O C]

/-- Evaluation at the universal tuple is the identity. -/
@[simp]
theorem tupleEval_univTuple : tupleEval (univTuple O C ι) = AlgHom.id O _ := by
  rw [← fiberwiseMul_id O fun _ : ι ↦ C, fiberwiseMul_def]
  simp only [tupleEval, univTuple, WithConv.ofConv_toConv, id_eq]

/-- A function on `H^ι` is determined by its value at the universal tuple. -/
theorem tupleEval_univTuple_injective : Injective (tupleEval (univTuple O C ι)) := by
  rw [tupleEval_univTuple]
  exact injective_id

omit [DecidableEq κ] in
/-- The value of a function with the coordinates `ζ` is the value at the tuple `x ∘ ζ`. -/
@[simp]
theorem tupleEval_fiberwiseMul (ζ : κ → ι) (x : ι → WithConv (C →ₐ[O] S))
    (f : ⨂[O] _ : κ, C) :
    tupleEval x (fiberwiseMul (A := fun _ : ι ↦ C) ζ f) = tupleEval (x ∘ ζ) f := by
  simp only [fiberwiseMul_def, ← AlgHom.comp_apply, tupleEval, comp_productMap,
    productMap_comp_singleAlgHom, comp_apply]

end CommSemiring

/-- Each tuple is the image of the universal tuple. The `simp` form is
`TauCeti.HopfAlgebra.tupleEval_comp_univTuple`. -/
theorem mapValue_tupleEval_univTuple [CommSemiring C] [Bialgebra O C]
    (x : ι → WithConv (C →ₐ[O] S)) (i : ι) :
    AlgHom.mapValue (tupleEval x) (univTuple O C ι i) = x i := by
  simp

end Evaluation

variable [CommSemiring C] [HopfAlgebra O C]

section Along

variable {N : Type x} [CommSemiring N] [Bialgebra O N]

/-- The algebra `O[H^ι]^N` of functions on `H^ι` that are invariant under simultaneous conjugation
by `N`, for the homomorphism `N → H` of affine groups with the map `r` on coordinate algebras: the
conjugate of the universal tuple by the image of the universal point of `N` has the same value as
the universal tuple. -/
def _root_.BialgHom.tupleInvariantsAlong (r : C →ₐc[O] N) (ι : Type w) [Fintype ι] [DecidableEq ι] :
    Subalgebra O (⨂[O] _ : ι, C) :=
  AlgHom.equalizer
    (tupleEval fun i ↦
      BialgHom.mapDomain r
          (toConv (Algebra.TensorProduct.includeRight : N →ₐ[O] (⨂[O] _ : ι, C) ⊗[O] N)) *
        AlgHom.mapValue Algebra.TensorProduct.includeLeft (univTuple O C ι i) *
          (BialgHom.mapDomain r
            (toConv (Algebra.TensorProduct.includeRight : N →ₐ[O] (⨂[O] _ : ι, C) ⊗[O] N)))⁻¹)
    Algebra.TensorProduct.includeLeft

variable {r : C →ₐc[O] N}

/-- The value of a function in `O[H^ι]^N` does not change when the tuple is conjugated by the image
of a point of `N`. -/
theorem tupleEval_conj_mapDomain {f : ⨂[O] _ : ι, C} (hf : f ∈ r.tupleInvariantsAlong ι)
    (g : WithConv (N →ₐ[O] S)) (x : ι → WithConv (C →ₐ[O] S)) :
    tupleEval (fun i ↦ BialgHom.mapDomain r g * x i * (BialgHom.mapDomain r g)⁻¹) f =
      tupleEval x f := by
  let φ : (⨂[O] _ : ι, C) ⊗[O] N →ₐ[O] S :=
    Algebra.TensorProduct.productMap (tupleEval x) g.ofConv
  have hleft : φ.comp Algebra.TensorProduct.includeLeft = tupleEval x :=
    Algebra.TensorProduct.productMap_left _ _
  have hg : AlgHom.mapValue φ
      (BialgHom.mapDomain r (toConv Algebra.TensorProduct.includeRight)) =
        BialgHom.mapDomain r g := by
    rw [← BialgHom.mapDomain_mapValue_apply, AlgHom.mapValue_apply, WithConv.ofConv_toConv,
      Algebra.TensorProduct.productMap_right, WithConv.toConv_ofConv]
  have hg' : AlgHom.mapValue φ
      (BialgHom.mapDomain r (toConv Algebra.TensorProduct.includeRight))⁻¹ =
        (BialgHom.mapDomain r g)⁻¹ :=
    (map_inv _ _).trans (congrArg _ hg)
  have hx (i : ι) : AlgHom.mapValue φ
      (AlgHom.mapValue Algebra.TensorProduct.includeLeft (univTuple O C ι i)) = x i := by
    rw [AlgHom.mapValue_mapValue, hleft, mapValue_tupleEval_univTuple]
  have h := congrArg φ ((AlgHom.mem_equalizer _ _ _).mp hf)
  rw [map_tupleEval] at h
  simp only [map_mul, hg', hg, hx] at h
  exact h.trans (AlgHom.congr_fun hleft f)

/-- **Invariance over each coefficient algebra.** A function on `H^ι` is in `O[H^ι]^N` exactly when
its values at tuples over each commutative `O`-algebra do not change under conjugation by the points
of `N`. -/
theorem mem_tupleInvariantsAlong_iff {f : ⨂[O] _ : ι, C} :
    f ∈ r.tupleInvariantsAlong ι ↔
      ∀ (S : Type (max u v w x)) [CommSemiring S] [Algebra O S] (g : WithConv (N →ₐ[O] S))
        (x : ι → WithConv (C →ₐ[O] S)),
        tupleEval (fun i ↦ BialgHom.mapDomain r g * x i * (BialgHom.mapDomain r g)⁻¹) f =
          tupleEval x f := by
  refine ⟨fun hf S _ _ g x ↦ tupleEval_conj_mapDomain hf g x, fun h ↦ ?_⟩
  refine (AlgHom.mem_equalizer _ _ _).mpr ((h _ _ _).trans ?_)
  rw [← map_tupleEval, tupleEval_univTuple, AlgHom.id_apply]

/-- If `H` is commutative, each function on `H^ι` is invariant under conjugation by `N`. -/
@[simp]
theorem _root_.BialgHom.tupleInvariantsAlong_eq_top [Coalgebra.IsCocomm O C] (r : C →ₐc[O] N)
    (ι : Type w) [Fintype ι] [DecidableEq ι] : r.tupleInvariantsAlong ι = ⊤ :=
  Algebra.eq_top_iff.mpr fun _ ↦ mem_tupleInvariantsAlong_iff.mpr fun _ _ _ g x ↦ by
    simp only [mul_comm (BialgHom.mapDomain r g), mul_inv_cancel_right]

/-- A function that is invariant under conjugation by `N` is invariant under conjugation by each
group `N'` that maps to `N`. -/
theorem _root_.BialgHom.tupleInvariantsAlong_le_comp {N' : Type*} [CommSemiring N'] [Bialgebra O N']
    (s : N →ₐc[O] N') : r.tupleInvariantsAlong ι ≤ (s.comp r).tupleInvariantsAlong ι :=
  fun _ hf ↦ mem_tupleInvariantsAlong_iff.mpr fun S _ _ g x ↦ by
    simpa only [BialgHom.mapDomain_comp, MonoidHom.comp_apply] using
      tupleEval_conj_mapDomain hf (BialgHom.mapDomain s g) x

/-- The pullback `O[H^κ]^N → O[H^ι]^N` along the map `H^ι → H^κ` selecting coordinates `ζ`. -/
def reindexInvariants (ζ : κ → ι) : r.tupleInvariantsAlong κ →ₐ[O] r.tupleInvariantsAlong ι :=
  ((fiberwiseMul (A := fun _ : ι ↦ C) ζ).comp (r.tupleInvariantsAlong κ).val).codRestrict _
    fun f ↦ mem_tupleInvariantsAlong_iff.mpr fun S _ _ g x ↦ by
      simp only [AlgHom.comp_apply, tupleEval_fiberwiseMul]
      exact tupleEval_conj_mapDomain f.property g (x ∘ ζ)

theorem coe_reindexInvariants (ζ : κ → ι) (f : r.tupleInvariantsAlong κ) :
    (reindexInvariants ζ f : ⨂[O] _ : ι, C) =
      fiberwiseMul (A := fun _ : ι ↦ C) ζ f.val := by
  rw [reindexInvariants, AlgHom.coe_codRestrict, AlgHom.comp_apply, Subalgebra.val_apply]

/-- The value of a reindexed function is the value at the reindexed tuple. -/
@[simp]
theorem tupleEval_reindexInvariants (ζ : κ → ι) (f : r.tupleInvariantsAlong κ)
    (x : ι → WithConv (C →ₐ[O] S)) :
    tupleEval x (reindexInvariants ζ f : ⨂[O] _ : ι, C) = tupleEval (x ∘ ζ) f.val := by
  rw [coe_reindexInvariants, tupleEval_fiberwiseMul]

@[simp]
theorem reindexInvariants_id :
    reindexInvariants (id : ι → ι) = AlgHom.id O (r.tupleInvariantsAlong ι) :=
  AlgHom.ext fun f ↦ Subtype.ext <| by
    rw [coe_reindexInvariants, AlgHom.id_apply]
    exact AlgHom.congr_fun (fiberwiseMul_id O fun _ : ι ↦ C) f.val

theorem reindexInvariants_comp (ζ : κ → ι) (ξ : τ → κ) :
    reindexInvariants (r := r) (ζ ∘ ξ) =
      (reindexInvariants ζ).comp (reindexInvariants ξ) :=
  AlgHom.ext fun f ↦ Subtype.ext <| by
    rw [AlgHom.comp_apply, coe_reindexInvariants, coe_reindexInvariants,
      coe_reindexInvariants]
    exact AlgHom.congr_fun (fiberwiseMul_comp (R := O) (A := fun _ : ι ↦ C) ζ ξ).symm f.val

@[simp]
theorem reindexInvariants_reindexInvariants (ζ : κ → ι) (ξ : τ → κ)
    (f : r.tupleInvariantsAlong τ) :
    reindexInvariants ζ (reindexInvariants ξ f) = reindexInvariants (ζ ∘ ξ) f :=
  (AlgHom.congr_fun (reindexInvariants_comp ζ ξ) f).symm

/-- The inclusion of invariant algebras for two groups that act by conjugation commutes with the
reindexing of coordinates. -/
theorem inclusion_reindexInvariants {N' : Type*} [CommSemiring N'] [Bialgebra O N']
    {r' : C →ₐc[O] N'} (hκ : r.tupleInvariantsAlong κ ≤ r'.tupleInvariantsAlong κ)
    (hι : r.tupleInvariantsAlong ι ≤ r'.tupleInvariantsAlong ι) (ζ : κ → ι)
    (f : r.tupleInvariantsAlong κ) :
    Subalgebra.inclusion hι (reindexInvariants ζ f) =
      reindexInvariants ζ (Subalgebra.inclusion hκ f) :=
  Subtype.ext <| by
    rw [Subalgebra.coe_inclusion, coe_reindexInvariants, coe_reindexInvariants,
      Subalgebra.coe_inclusion]

private theorem mapValue_contractNth (x : Fin (n + 2) → WithConv (C →ₐ[O] S))
    (y : Fin (n + 2) → WithConv (C →ₐ[O] ⨂[O] _ : Fin (n + 2), C))
    (i : Fin (n + 1)) :
    AlgHom.mapValue (tupleEval x) (Fin.contractNth (Fin.last n).castSucc (· * ·) y i) =
      Fin.contractNth (Fin.last n).castSucc (· * ·)
        (fun j ↦ AlgHom.mapValue (tupleEval x) (y j)) i :=
  congrFun (Fin.comp_contractNth (· * ·) (· * ·)
    (map_mul (AlgHom.mapValue (tupleEval x))) _ y) i

/-- The pullback `O[Hⁿ⁺¹]^N → O[Hⁿ⁺²]^N` along the multiplication of the last two coordinates. -/
def mergeInvariants :
    r.tupleInvariantsAlong (Fin (n + 1)) →ₐ[O] r.tupleInvariantsAlong (Fin (n + 2)) :=
  ((tupleEval (Fin.contractNth (Fin.last n).castSucc (· * ·) (univTuple O C (Fin (n + 2))))).comp
    (r.tupleInvariantsAlong (Fin (n + 1))).val).codRestrict _ fun f ↦
      mem_tupleInvariantsAlong_iff.mpr fun S _ _ g x ↦ by
        simp only [AlgHom.comp_apply, map_tupleEval, mapValue_contractNth,
          mapValue_tupleEval_univTuple]
        refine Eq.trans ?_ (tupleEval_conj_mapDomain f.property g
          (Fin.contractNth (Fin.last n).castSucc (· * ·) x))
        exact congrArg (tupleEval · f.val) (Fin.comp_contractNth (· * ·) (· * ·)
          (map_mul (MulAut.conj (BialgHom.mapDomain r g))) (Fin.last n).castSucc x).symm

theorem coe_mergeInvariants (f : r.tupleInvariantsAlong (Fin (n + 1))) :
    (mergeInvariants f : ⨂[O] _ : Fin (n + 2), C) =
      tupleEval (Fin.contractNth (Fin.last n).castSucc (· * ·) (univTuple O C (Fin (n + 2))))
        f.val := by
  rw [mergeInvariants, AlgHom.coe_codRestrict, AlgHom.comp_apply, Subalgebra.val_apply]

/-- The value of a merged function is the value at the tuple with merged last entries. -/
@[simp]
theorem tupleEval_mergeInvariants (f : r.tupleInvariantsAlong (Fin (n + 1)))
    (x : Fin (n + 2) → WithConv (C →ₐ[O] S)) :
    tupleEval x (mergeInvariants f : ⨂[O] _ : Fin (n + 2), C) =
      tupleEval (Fin.contractNth (Fin.last n).castSucc (· * ·) x) f.val := by
  rw [coe_mergeInvariants, map_tupleEval]
  simp only [mapValue_contractNth, mapValue_tupleEval_univTuple]

/-- The inclusion of invariant algebras for two groups that act by conjugation commutes with the
multiplication of the last two coordinates. -/
theorem inclusion_mergeInvariants {N' : Type*} [CommSemiring N'] [Bialgebra O N']
    {r' : C →ₐc[O] N'}
    (h : r.tupleInvariantsAlong (Fin (n + 1)) ≤ r'.tupleInvariantsAlong (Fin (n + 1)))
    (h' : r.tupleInvariantsAlong (Fin (n + 2)) ≤ r'.tupleInvariantsAlong (Fin (n + 2)))
    (f : r.tupleInvariantsAlong (Fin (n + 1))) :
    Subalgebra.inclusion h' (mergeInvariants f) =
      mergeInvariants (Subalgebra.inclusion h f) :=
  Subtype.ext <| by
    rw [Subalgebra.coe_inclusion, coe_mergeInvariants, coe_mergeInvariants,
      Subalgebra.coe_inclusion]

end Along

section Invariants

variable (O C ι) in
/-- The algebra `O[H^ι]^H` of functions on `H^ι` that are invariant under simultaneous conjugation
by `H`: the conjugate of the universal tuple by the universal point has the same value as the
universal tuple. -/
abbrev tupleInvariants : Subalgebra O (⨂[O] _ : ι, C) :=
  (BialgHom.id O C).tupleInvariantsAlong ι

/-- The value of an invariant function does not change when the tuple is conjugated by a point. -/
theorem tupleEval_conj {f : ⨂[O] _ : ι, C} (hf : f ∈ tupleInvariants O C ι)
    (g : WithConv (C →ₐ[O] S)) (x : ι → WithConv (C →ₐ[O] S)) :
    tupleEval (fun i ↦ g * x i * g⁻¹) f = tupleEval x f := by
  simpa only [BialgHom.mapDomain_id, MonoidHom.id_apply] using tupleEval_conj_mapDomain hf g x

/-- **Invariance over each coefficient algebra.** A function on `H^ι` is in `O[H^ι]^H` exactly when
its values at tuples over each commutative `O`-algebra do not change under conjugation. -/
theorem mem_tupleInvariants_iff {f : ⨂[O] _ : ι, C} :
    f ∈ tupleInvariants O C ι ↔
      ∀ (S : Type (max u v w)) [CommSemiring S] [Algebra O S] (g : WithConv (C →ₐ[O] S))
        (x : ι → WithConv (C →ₐ[O] S)),
        tupleEval (fun i ↦ g * x i * g⁻¹) f = tupleEval x f := by
  simpa only [BialgHom.mapDomain_id, MonoidHom.id_apply] using
    mem_tupleInvariantsAlong_iff (r := BialgHom.id O C) (f := f)

/-- A function that is invariant under conjugation by `H` is invariant under conjugation by each
group `N` that maps to `H`. -/
theorem _root_.BialgHom.tupleInvariants_le_tupleInvariantsAlong {N : Type*} [CommSemiring N]
    [Bialgebra O N] (r : C →ₐc[O] N) : tupleInvariants O C ι ≤ r.tupleInvariantsAlong ι := by
  simpa only [BialgHom.comp_id] using
    BialgHom.tupleInvariantsAlong_le_comp (ι := ι) (r := BialgHom.id O C) r

/-- For an isomorphism `N ≃ H`, conjugation by `N` and conjugation by `H` have the same
invariants. -/
theorem tupleInvariantsAlong_eq_of_bijective {N : Type*} [CommSemiring N] [Bialgebra O N]
    {r : C →ₐc[O] N} (hr : Bijective r) :
    r.tupleInvariantsAlong ι = tupleInvariants O C ι := by
  let e := BialgEquiv.ofBijective r hr
  have he : e.toBialgHom = r := BialgHom.ext fun _ ↦ BialgEquiv.ofBijective_apply r hr _
  have h : e.symm.toBialgHom.comp r = BialgHom.id O C := by
    simpa only [he] using e.symm_comp
  refine le_antisymm ?_ (r.tupleInvariants_le_tupleInvariantsAlong)
  simpa only [h] using BialgHom.tupleInvariantsAlong_le_comp (ι := ι) (r := r) e.symm.toBialgHom

end Invariants

end TauCeti.HopfAlgebra
