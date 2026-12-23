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

Evaluation on a universal tuple defines invariants for every finite index type. Reindexing
and multiplication of the last two entries induce pullbacks on the invariant algebras.

The group that conjugates can be different from the group of the tuples. For a homomorphism
`N → H` of affine groups, `tupleInvariantsAlong` is the algebra `O[H^ι]^N` of functions that are
invariant under conjugation by `N`. The main example is the identity component of `H`. The algebra
`tupleInvariants` is the case of the identity of `H`.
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

variable {N : Type x} [CommSemiring N] [HopfAlgebra O N]

/-- The algebra `O[H^ι]^N` of functions on `H^ι` that are invariant under simultaneous conjugation
by `N`, for the homomorphism `N → H` of affine groups with the map `r` on coordinate algebras: the
conjugate of the universal tuple by the image of the universal point of `N` has the same value as
the universal tuple. -/
def tupleInvariantsAlong (r : C →ₐc[O] N) (ι : Type w) [Fintype ι] [DecidableEq ι] :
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
theorem tupleEval_conj_mapDomain {f : ⨂[O] _ : ι, C} (hf : f ∈ tupleInvariantsAlong r ι)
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
    f ∈ tupleInvariantsAlong r ι ↔
      ∀ (S : Type (max u v w x)) [CommSemiring S] [Algebra O S] (g : WithConv (N →ₐ[O] S))
        (x : ι → WithConv (C →ₐ[O] S)),
        tupleEval (fun i ↦ BialgHom.mapDomain r g * x i * (BialgHom.mapDomain r g)⁻¹) f =
          tupleEval x f := by
  refine ⟨fun hf S _ _ g x ↦ tupleEval_conj_mapDomain hf g x, fun h ↦ ?_⟩
  refine (AlgHom.mem_equalizer _ _ _).mpr ((h _ _ _).trans ?_)
  rw [← map_tupleEval, tupleEval_univTuple, AlgHom.id_apply]

/-- A function that is invariant under conjugation by `N` is invariant under conjugation by each
group `N'` that maps to `N`. -/
theorem tupleInvariantsAlong_le_comp {N' : Type*} [CommSemiring N'] [HopfAlgebra O N']
    (s : N →ₐc[O] N') : tupleInvariantsAlong r ι ≤ tupleInvariantsAlong (s.comp r) ι :=
  fun _ hf ↦ mem_tupleInvariantsAlong_iff.mpr fun S _ _ g x ↦ by
    simpa only [BialgHom.mapDomain_comp, MonoidHom.comp_apply] using
      tupleEval_conj_mapDomain hf (BialgHom.mapDomain s g) x

/-- The pullback `O[H^κ]^N → O[H^ι]^N` along the map `H^ι → H^κ` selecting coordinates `ζ`. -/
def reindexInvariantsAlong (ζ : κ → ι) : tupleInvariantsAlong r κ →ₐ[O] tupleInvariantsAlong r ι :=
  ((fiberwiseMul (A := fun _ : ι ↦ C) ζ).comp (tupleInvariantsAlong r κ).val).codRestrict _
    fun f ↦ mem_tupleInvariantsAlong_iff.mpr fun S _ _ g x ↦ by
      simp only [AlgHom.comp_apply, tupleEval_fiberwiseMul]
      exact tupleEval_conj_mapDomain f.property g (x ∘ ζ)

theorem coe_reindexInvariantsAlong (ζ : κ → ι) (f : tupleInvariantsAlong r κ) :
    (reindexInvariantsAlong ζ f : ⨂[O] _ : ι, C) =
      fiberwiseMul (A := fun _ : ι ↦ C) ζ f.val := by
  rw [reindexInvariantsAlong, AlgHom.coe_codRestrict, AlgHom.comp_apply, Subalgebra.val_apply]

/-- The value of a reindexed function is the value at the reindexed tuple. -/
@[simp]
theorem tupleEval_reindexInvariantsAlong (ζ : κ → ι) (f : tupleInvariantsAlong r κ)
    (x : ι → WithConv (C →ₐ[O] S)) :
    tupleEval x (reindexInvariantsAlong ζ f : ⨂[O] _ : ι, C) = tupleEval (x ∘ ζ) f.val := by
  rw [coe_reindexInvariantsAlong, tupleEval_fiberwiseMul]

@[simp]
theorem reindexInvariantsAlong_id :
    reindexInvariantsAlong (id : ι → ι) = AlgHom.id O (tupleInvariantsAlong r ι) :=
  AlgHom.ext fun f ↦ Subtype.ext <| by
    rw [coe_reindexInvariantsAlong, AlgHom.id_apply]
    exact AlgHom.congr_fun (fiberwiseMul_id O fun _ : ι ↦ C) f.val

theorem reindexInvariantsAlong_comp (ζ : κ → ι) (ξ : τ → κ) :
    reindexInvariantsAlong (r := r) (ζ ∘ ξ) =
      (reindexInvariantsAlong ζ).comp (reindexInvariantsAlong ξ) :=
  AlgHom.ext fun f ↦ Subtype.ext <| by
    rw [AlgHom.comp_apply, coe_reindexInvariantsAlong, coe_reindexInvariantsAlong,
      coe_reindexInvariantsAlong]
    exact AlgHom.congr_fun (fiberwiseMul_comp (R := O) (A := fun _ : ι ↦ C) ζ ξ).symm f.val

@[simp]
theorem reindexInvariantsAlong_reindexInvariantsAlong (ζ : κ → ι) (ξ : τ → κ)
    (f : tupleInvariantsAlong r τ) :
    reindexInvariantsAlong ζ (reindexInvariantsAlong ξ f) = reindexInvariantsAlong (ζ ∘ ξ) f :=
  (AlgHom.congr_fun (reindexInvariantsAlong_comp ζ ξ) f).symm

private theorem mapValue_contractNth (x : Fin (n + 2) → WithConv (C →ₐ[O] S))
    (y : Fin (n + 2) → WithConv (C →ₐ[O] ⨂[O] _ : Fin (n + 2), C))
    (i : Fin (n + 1)) :
    AlgHom.mapValue (tupleEval x) (Fin.contractNth (Fin.last n).castSucc (· * ·) y i) =
      Fin.contractNth (Fin.last n).castSucc (· * ·)
        (fun j ↦ AlgHom.mapValue (tupleEval x) (y j)) i :=
  congrFun (Fin.comp_contractNth (· * ·) (· * ·)
    (map_mul (AlgHom.mapValue (tupleEval x))) _ y) i

/-- The pullback `O[Hⁿ⁺¹]^N → O[Hⁿ⁺²]^N` along the multiplication of the last two coordinates. -/
def mergeInvariantsAlong :
    tupleInvariantsAlong r (Fin (n + 1)) →ₐ[O] tupleInvariantsAlong r (Fin (n + 2)) :=
  ((tupleEval (Fin.contractNth (Fin.last n).castSucc (· * ·) (univTuple O C (Fin (n + 2))))).comp
    (tupleInvariantsAlong r (Fin (n + 1))).val).codRestrict _ fun f ↦
      mem_tupleInvariantsAlong_iff.mpr fun S _ _ g x ↦ by
        simp only [AlgHom.comp_apply, map_tupleEval, mapValue_contractNth,
          mapValue_tupleEval_univTuple]
        refine Eq.trans ?_ (tupleEval_conj_mapDomain f.property g
          (Fin.contractNth (Fin.last n).castSucc (· * ·) x))
        exact congrArg (tupleEval · f.val) (Fin.comp_contractNth (· * ·) (· * ·)
          (map_mul (MulAut.conj (BialgHom.mapDomain r g))) (Fin.last n).castSucc x).symm

theorem coe_mergeInvariantsAlong (f : tupleInvariantsAlong r (Fin (n + 1))) :
    (mergeInvariantsAlong f : ⨂[O] _ : Fin (n + 2), C) =
      tupleEval (Fin.contractNth (Fin.last n).castSucc (· * ·) (univTuple O C (Fin (n + 2))))
        f.val := by
  rw [mergeInvariantsAlong, AlgHom.coe_codRestrict, AlgHom.comp_apply, Subalgebra.val_apply]

/-- The value of a merged function is the value at the tuple with merged last entries. -/
@[simp]
theorem tupleEval_mergeInvariantsAlong (f : tupleInvariantsAlong r (Fin (n + 1)))
    (x : Fin (n + 2) → WithConv (C →ₐ[O] S)) :
    tupleEval x (mergeInvariantsAlong f : ⨂[O] _ : Fin (n + 2), C) =
      tupleEval (Fin.contractNth (Fin.last n).castSucc (· * ·) x) f.val := by
  rw [coe_mergeInvariantsAlong, map_tupleEval]
  simp only [mapValue_contractNth, mapValue_tupleEval_univTuple]

end Along

section Invariants

variable (O C ι) in
/-- The algebra `O[H^ι]^H` of functions on `H^ι` that are invariant under simultaneous conjugation
by `H`: the conjugate of the universal tuple by the universal point has the same value as the
universal tuple. -/
def tupleInvariants : Subalgebra O (⨂[O] _ : ι, C) :=
  tupleInvariantsAlong (BialgHom.id O C) ι

variable (O C ι) in
/-- The functions that are invariant under conjugation by `H` are the invariants along the identity
of `H`. -/
theorem tupleInvariantsAlong_id :
    tupleInvariantsAlong (BialgHom.id O C) ι = tupleInvariants O C ι :=
  (rfl)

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
  rw [← tupleInvariantsAlong_id, mem_tupleInvariantsAlong_iff]
  simp only [BialgHom.mapDomain_id, MonoidHom.id_apply]

/-- A function that is invariant under conjugation by `H` is invariant under conjugation by each
group `N` that maps to `H`. -/
theorem tupleInvariants_le_tupleInvariantsAlong {N : Type*} [CommSemiring N] [HopfAlgebra O N]
    (r : C →ₐc[O] N) : tupleInvariants O C ι ≤ tupleInvariantsAlong r ι :=
  tupleInvariantsAlong_le_comp (r := BialgHom.id O C) r

/-- For an isomorphism `N ≃ H`, conjugation by `N` and conjugation by `H` have the same
invariants. -/
theorem tupleInvariantsAlong_eq_of_bijective {N : Type*} [CommSemiring N] [HopfAlgebra O N]
    {r : C →ₐc[O] N} (hr : Bijective r) :
    tupleInvariantsAlong r ι = tupleInvariants O C ι := by
  refine le_antisymm (fun f hf ↦ mem_tupleInvariants_iff.mpr fun S _ _ g x ↦ ?_)
    (tupleInvariants_le_tupleInvariantsAlong r)
  let e := BialgEquiv.ofBijective r hr
  have he : e.toBialgHom = r := BialgHom.ext fun _ ↦ BialgEquiv.ofBijective_apply r hr _
  have hg : BialgHom.mapDomain r (e.mapDomainMulEquiv.symm g) = g := by
    rw [← he, ← BialgEquiv.mapDomainMulEquiv_apply, MulEquiv.apply_symm_apply]
  simpa only [hg] using tupleEval_conj_mapDomain hf (e.mapDomainMulEquiv.symm g) x

/-- The pullback `O[H^κ]^H → O[H^ι]^H` along the map `H^ι → H^κ` selecting coordinates `ζ`. -/
def reindexInvariants (ζ : κ → ι) : tupleInvariants O C κ →ₐ[O] tupleInvariants O C ι :=
  reindexInvariantsAlong (r := BialgHom.id O C) ζ

theorem coe_reindexInvariants (ζ : κ → ι) (f : tupleInvariants O C κ) :
    (reindexInvariants ζ f : ⨂[O] _ : ι, C) =
      fiberwiseMul (A := fun _ : ι ↦ C) ζ f.val :=
  coe_reindexInvariantsAlong (r := BialgHom.id O C) ζ f

/-- The value of a reindexed function is the value at the reindexed tuple. -/
@[simp]
theorem tupleEval_reindexInvariants (ζ : κ → ι) (f : tupleInvariants O C κ)
    (x : ι → WithConv (C →ₐ[O] S)) :
    tupleEval x (reindexInvariants ζ f : ⨂[O] _ : ι, C) = tupleEval (x ∘ ζ) f.val :=
  tupleEval_reindexInvariantsAlong (r := BialgHom.id O C) ζ f x

@[simp]
theorem reindexInvariants_id :
    reindexInvariants (id : ι → ι) = AlgHom.id O (tupleInvariants O C ι) :=
  reindexInvariantsAlong_id (r := BialgHom.id O C)

theorem reindexInvariants_comp (ζ : κ → ι) (ξ : τ → κ) :
    reindexInvariants (O := O) (C := C) (ζ ∘ ξ) =
      (reindexInvariants ζ).comp (reindexInvariants ξ) :=
  reindexInvariantsAlong_comp (r := BialgHom.id O C) ζ ξ

@[simp]
theorem reindexInvariants_reindexInvariants (ζ : κ → ι) (ξ : τ → κ)
    (f : tupleInvariants O C τ) :
    reindexInvariants ζ (reindexInvariants ξ f) = reindexInvariants (ζ ∘ ξ) f :=
  (AlgHom.congr_fun (reindexInvariants_comp ζ ξ) f).symm

/-- The pullback `O[Hⁿ⁺¹]^H → O[Hⁿ⁺²]^H` along the multiplication of the last two coordinates. -/
def mergeInvariants : tupleInvariants O C (Fin (n + 1)) →ₐ[O] tupleInvariants O C (Fin (n + 2)) :=
  mergeInvariantsAlong (r := BialgHom.id O C)

theorem coe_mergeInvariants (f : tupleInvariants O C (Fin (n + 1))) :
    (mergeInvariants f : ⨂[O] _ : Fin (n + 2), C) =
      tupleEval (Fin.contractNth (Fin.last n).castSucc (· * ·) (univTuple O C (Fin (n + 2))))
        f.val :=
  coe_mergeInvariantsAlong (r := BialgHom.id O C) f

/-- The value of a merged function is the value at the tuple with merged last entries. -/
@[simp]
theorem tupleEval_mergeInvariants (f : tupleInvariants O C (Fin (n + 1)))
    (x : Fin (n + 2) → WithConv (C →ₐ[O] S)) :
    tupleEval x (mergeInvariants f : ⨂[O] _ : Fin (n + 2), C) =
      tupleEval (Fin.contractNth (Fin.last n).castSucc (· * ·) x) f.val :=
  tupleEval_mergeInvariantsAlong (r := BialgHom.id O C) f x

end Invariants

end TauCeti.HopfAlgebra
