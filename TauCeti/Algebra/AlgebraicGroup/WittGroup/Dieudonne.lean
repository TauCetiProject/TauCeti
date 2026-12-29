/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.Module
public import TauCeti.Algebra.AlgebraicGroup.WittGroup.Primitive
public import TauCeti.Algebra.Module.LinearMap.NatLERec
public import TauCeti.RingTheory.WittVector.Dieudonne.Truncated
import TauCeti.Algebra.Colimit.Module.Range

/-!
# The Dieudonné module of a unipotent commutative group

Let `k` be a perfect ring of characteristic `p` and let `H` be a commutative bialgebra over `k`,
that is, the coordinate algebra of an affine monoid scheme `G`, which is an affine group scheme when
`H` is a Hopf algebra. The homomorphisms `G → W_n` to the Witt vector group are the primitive Witt
vectors of length `n` over `H` (`TauCeti.WittGroup.primitive`). They form a submodule of `W_n(H)`
over the Dieudonné ring `D_k = W(k)[F, V]` (`TauCeti.WittGroup.primitiveSubmodule`), on which `F`
and `V` act by composition with the Frobenius and the Verschiebung of `W_n`, and `ξ ∈ W(k)` acts
through multiplication by `σ⁻ⁿ(ξ)`. With this twist, composition with the Verschiebung
`v : W_n → W_{n+1}` is linear over `D_k`. The colimit

`M(G) = colim_n Hom(G, W_n)`

along `v` is therefore a `D_k`-module, `TauCeti.UnipotentDieudonneModule p k H`, contravariant in
`G`. When `k` is a field and `G` is a finite commutative unipotent `p`-group, this is the
contravariant Dieudonné module of `G`.

The construction makes sense for every commutative bialgebra, but it only detects homomorphisms to
the unipotent groups `W_n`: it vanishes exactly when `G` has no nontrivial homomorphism to `𝔾ₐ`, for
instance when `G` is a diagonalizable group such as `μ_p`. The Dieudonné module of a finite group of
multiplicative type is defined by Cartier duality instead, and is not treated here.

## Main declarations

* `TauCeti.WittGroup.primitiveSubmodule`: the primitive Witt vectors as a `D_k`-module. It is
  identified with the additive group `TauCeti.WittGroup.primitive`, hence with `Hom(G, W_n)`, by
  `TauCeti.WittGroup.primitiveSubmoduleAddEquiv`. The action of `F` and `V` on homomorphisms
  `G → W_n` is described by `TauCeti.WittGroup.dieudonneRing_F_smul_toAdd_primitiveMulEquiv` and
  `TauCeti.WittGroup.dieudonneRing_V_smul_toAdd_primitiveMulEquiv`.
* `TauCeti.UnipotentDieudonneModule p k H`: the colimit of the primitive Witt vectors along the
  Verschiebung, with the canonical maps `TauCeti.UnipotentDieudonneModule.of`, which are injective
  (`TauCeti.UnipotentDieudonneModule.of_injective`), and the universal property
  `TauCeti.UnipotentDieudonneModule.lift`.
* `TauCeti.UnipotentDieudonneModule.V_pow_smul_eq_zero_iff`: the kernel of `Vⁿ` on `M(G)` is
  `Hom(G, W_n)`. In particular `V` acts locally nilpotently; on the class of a primitive Witt vector
  it acts by truncation (`TauCeti.UnipotentDieudonneModule.V_smul_of`).
* `TauCeti.UnipotentDieudonneModule.subsingleton_iff`: `M(G) = 0` if and only if there is no
  nontrivial homomorphism `G → 𝔾ₐ`; this is the case for diagonalizable groups.
* `TauCeti.UnipotentDieudonneModule.tensorEquiv`: `M(G × G') ≃ M(G) × M(G')`.
* `TauCeti.unipotentDieudonneFunctor`: the functor from commutative Hopf algebras to modules over
  the Dieudonné ring. Composed with the inverse of `TauCeti.DieudonneModule.equivModuleCat` it takes
  values in Dieudonné modules.

## References

* R. Pink, *Finite group schemes*, lecture course WS 2004/05, ETH Zürich lecture notes, §23,
  Proposition 23.1, and §27, <https://people.math.ethz.ch/~pink/ftp/FGS/CompleteNotes.pdf>.
* M. Demazure, *Lectures on p-divisible groups*, Lecture Notes in Mathematics 302, Springer,
  1972, Chapter III, §5.
-/

public section

noncomputable section

open CategoryTheory WithConv
open Algebra.TensorProduct (includeLeft includeRight)
open TruncatedWittVector (map mapDieudonne verschiebungDieudonne)
open scoped TensorProduct

namespace TauCeti

universe u v w

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (k : Type u) [CommRing k] [CharP k p] [PerfectRing k p]
  (H : Type v) [CommRing H] [Bialgebra k H] {K : Type w} [CommRing K] [Bialgebra k K]

namespace WittGroup

/-! ### Primitive Witt vectors as a module over the Dieudonné ring -/

/-- The primitive Witt vectors `TauCeti.WittGroup.primitive p n k H` as a submodule of `W_n(H)`
over the Dieudonné ring. -/
def primitiveSubmodule : Submodule (DieudonneRing p k) (TruncatedWittVector p n H) :=
  LinearMap.eqLocus (mapDieudonne p k n (Bialgebra.comulAlgHom k H))
    (mapDieudonne p k n includeLeft + mapDieudonne p k n includeRight)

variable {p n k H}

@[simp]
theorem mem_primitiveSubmodule {x : TruncatedWittVector p n H} :
    x ∈ primitiveSubmodule p n k H ↔ x ∈ primitive p n k H := by
  simp [primitiveSubmodule, mem_primitive_iff]

variable (p n k H) in
/-- The submodule `TauCeti.WittGroup.primitiveSubmodule` over the Dieudonné ring has the same
elements as the additive subgroup `TauCeti.WittGroup.primitive`. Composed with
`TauCeti.WittGroup.primitiveMulEquiv`, this identifies the group `Hom(G, W_n)` with
`primitiveSubmodule p n k H`. -/
def primitiveSubmoduleAddEquiv : primitiveSubmodule p n k H ≃+ primitive p n k H :=
  AddEquiv.addSubgroupCongr (H := (primitiveSubmodule p n k H).toAddSubgroup) <|
    AddSubgroup.ext fun _ ↦ mem_primitiveSubmodule

@[simp]
theorem coe_primitiveSubmoduleAddEquiv (x : primitiveSubmodule p n k H) :
    (primitiveSubmoduleAddEquiv p n k H x : TruncatedWittVector p n H) = x :=
  (rfl)

@[simp]
theorem coe_primitiveSubmoduleAddEquiv_symm (x : primitive p n k H) :
    ((primitiveSubmoduleAddEquiv p n k H).symm x : TruncatedWittVector p n H) = x :=
  (rfl)

/-- The generator `F` of the Dieudonné ring acts on homomorphisms `G → W_n` by composition with
the Frobenius of `W_n`. -/
theorem dieudonneRing_F_smul_toAdd_primitiveMulEquiv
    (f : WithConv (coordinateHopfAlgebra p n k →ₐc[k] H)) :
    DieudonneRing.F p k • ((primitiveMulEquiv f).toAdd : TruncatedWittVector p n H) =
      (primitiveMulEquiv (BialgHom.convPrecomp H (iterateFrobenius p n k 1).hom f)).toAdd := by
  ext i
  simp

/-- The generator `V` of the Dieudonné ring acts on homomorphisms `G → W_n` by composition with
the Verschiebung endomorphism `r ∘ v` of `W_n`. -/
theorem dieudonneRing_V_smul_toAdd_primitiveMulEquiv
    (f : WithConv (coordinateHopfAlgebra p n k →ₐc[k] H)) :
    DieudonneRing.V p k • ((primitiveMulEquiv f).toAdd : TruncatedWittVector p n H) =
      (primitiveMulEquiv (BialgHom.convPrecomp H
        (truncation p k n.le_succ ≫ verschiebung p k n).hom f)).toAdd := by
  rw [TruncatedWittVector.dieudonneRing_V_smul, ← toAdd_primitiveMulEquiv_convPrecomp_verschiebung,
    ← toAdd_primitiveMulEquiv_convPrecomp_truncation]
  simp [BialgHom.comp_assoc]

variable (p n k H) in
/-- The Verschiebung `v` as a map from primitive Witt vectors of length `n` to primitive Witt
vectors of length `n + 1`, linear over the Dieudonné ring. -/
def primitiveVerschiebung :
    primitiveSubmodule p n k H →ₗ[DieudonneRing p k] primitiveSubmodule p (n + 1) k H :=
  (verschiebungDieudonne p k n H).restrict fun x hx ↦ by simpa using hx

@[simp]
theorem coe_primitiveVerschiebung (x : primitiveSubmodule p n k H) :
    (primitiveVerschiebung p n k H x : TruncatedWittVector p (n + 1) H) =
      TruncatedWittVector.verschiebung n x := by
  simp [primitiveVerschiebung]

/-- The Verschiebung of primitive Witt vectors is injective. -/
theorem primitiveVerschiebung_injective : Function.Injective (primitiveVerschiebung p n k H) :=
  fun x y h ↦ Subtype.ext <| TruncatedWittVector.verschiebung_injective n <| by
    simpa using congrArg Subtype.val h

variable (n) in
/-- A bialgebra homomorphism `H → K` induces a map of primitive Witt vectors, linear over the
Dieudonné ring. -/
def primitiveMap (f : H →ₐc[k] K) :
    primitiveSubmodule p n k H →ₗ[DieudonneRing p k] primitiveSubmodule p n k K :=
  (mapDieudonne p k n (f : H →ₐ[k] K)).restrict fun _ hx ↦ by
    simpa using map_mem_primitive f (mem_primitiveSubmodule.1 hx)

@[simp]
theorem coe_primitiveMap (f : H →ₐc[k] K) (x : primitiveSubmodule p n k H) :
    (primitiveMap n f x : TruncatedWittVector p n K) = map n ((f : H →ₐ[k] K) : H →+* K) x := by
  simp [primitiveMap]

@[simp]
theorem primitiveMap_id : primitiveMap (p := p) n (BialgHom.id k H) = LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext (by simp)

theorem primitiveMap_comp {L : Type*} [CommRing L] [Bialgebra k L] (g : K →ₐc[k] L)
    (f : H →ₐc[k] K) :
    primitiveMap (p := p) n (g.comp f) = primitiveMap n g ∘ₗ primitiveMap n f :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    simpa using LinearMap.congr_fun
      (TruncatedWittVector.mapDieudonne_comp (g : K →ₐ[k] L) (f : H →ₐ[k] K)) x.val

/-- The trivial homomorphism of affine monoid schemes induces the zero map of primitive Witt
vectors. -/
@[simp]
theorem primitiveMap_unitBialgHom_comp_counitBialgHom :
    primitiveMap (p := p) n ((Bialgebra.unitBialgHom k K).comp (Bialgebra.counitBialgHom k H)) =
      0 := by
  ext x i
  simp [counit_coeff_eq_zero_of_mem_primitive (mem_primitiveSubmodule.1 x.property)]

/-- The Verschiebung of primitive Witt vectors is natural in the bialgebra. -/
theorem primitiveMap_comp_primitiveVerschiebung (f : H →ₐc[k] K) :
    primitiveMap (n + 1) f ∘ₗ primitiveVerschiebung p n k H =
      primitiveVerschiebung p n k K ∘ₗ primitiveMap n f :=
  LinearMap.ext fun x ↦ Subtype.ext (by simp)

end WittGroup

open WittGroup

/-! ### The colimit along the Verschiebung -/

/-- The **unipotent Dieudonné module** `colim_n Hom(G, W_n)` of a commutative bialgebra `H`, the
coordinate algebra of `G`: the colimit of the modules of primitive Witt vectors of length `n` over
the Dieudonné ring, along the Verschiebung `W_n(H) → W_{n+1}(H)`. For a finite commutative unipotent
`p`-group over a perfect field it is the contravariant Dieudonné module; it vanishes on
diagonalizable groups. -/
def UnipotentDieudonneModule : Type v :=
  Module.DirectLimit (fun n ↦ primitiveSubmodule p n k H)
    (LinearMap.natLERec fun n ↦ primitiveVerschiebung p n k H)

namespace UnipotentDieudonneModule

instance : AddCommGroup (UnipotentDieudonneModule p k H) :=
  inferInstanceAs <| AddCommGroup <| Module.DirectLimit (fun n ↦ primitiveSubmodule p n k H)
    (LinearMap.natLERec fun n ↦ primitiveVerschiebung p n k H)

instance : Module (DieudonneRing p k) (UnipotentDieudonneModule p k H) :=
  inferInstanceAs <| Module (DieudonneRing p k) <| Module.DirectLimit
    (fun n ↦ primitiveSubmodule p n k H) (LinearMap.natLERec fun n ↦ primitiveVerschiebung p n k H)

/-- The class in the unipotent Dieudonné module of a primitive Witt vector of length `n`. -/
def of : primitiveSubmodule p n k H →ₗ[DieudonneRing p k] UnipotentDieudonneModule p k H :=
  Module.DirectLimit.of (DieudonneRing p k) ℕ (fun n ↦ primitiveSubmodule p n k H)
    (LinearMap.natLERec fun n ↦ primitiveVerschiebung p n k H) n

variable {p n k H}

/-- A primitive Witt vector and its Verschiebung have the same class. -/
@[simp]
theorem of_primitiveVerschiebung (x : primitiveSubmodule p n k H) :
    of p (n + 1) k H (primitiveVerschiebung p n k H x) = of p n k H x := by
  rw [← LinearMap.natLERec_self_succ (fun n ↦ primitiveVerschiebung p n k H) n n.le_succ]
  exact Module.DirectLimit.of_f

/-- On the class of a primitive Witt vector of length `n + 1`, the generator `V` acts by truncation
to length `n`. -/
theorem V_smul_of (x : primitiveSubmodule p (n + 1) k H) :
    DieudonneRing.V p k • of p (n + 1) k H x =
      of p n k H ⟨TruncatedWittVector.truncate n.le_succ x.val,
        mem_primitiveSubmodule.2 <|
          truncate_mem_primitive _ (mem_primitiveSubmodule.1 x.property)⟩ := by
  rw [← map_smul, ← of_primitiveVerschiebung (n := n)]
  refine congrArg _ (Subtype.ext ?_)
  rw [Submodule.coe_smul, TruncatedWittVector.dieudonneRing_V_smul, coe_primitiveVerschiebung,
    TruncatedWittVector.truncate_verschiebung]

/-- Every element of the unipotent Dieudonné module is the class of a primitive Witt vector. -/
theorem exists_of (z : UnipotentDieudonneModule p k H) : ∃ n x, of p n k H x = z :=
  Module.DirectLimit.exists_of z

/-- The canonical map from the primitive Witt vectors of length `n` is injective: `Hom(G, W_n)` is a
submodule of the unipotent Dieudonné module. -/
theorem of_injective : Function.Injective (of p n k H) :=
  Module.DirectLimit.of_injective (G := fun n ↦ primitiveSubmodule p n k H)
    (fun _ _ ↦ LinearMap.natLERec_injective fun m ↦ primitiveVerschiebung_injective (n := m)) n

section Lift

variable {M : Type*} [AddCommMonoid M] [Module (DieudonneRing p k) M]

/-- Linear maps out of the unipotent Dieudonné module agree if they agree on classes of primitive
Witt vectors. -/
@[ext]
theorem hom_ext {f g : UnipotentDieudonneModule p k H →ₗ[DieudonneRing p k] M}
    (h : ∀ n, f ∘ₗ of p n k H = g ∘ₗ of p n k H) : f = g :=
  Module.DirectLimit.hom_ext h

/-- The universal property of the unipotent Dieudonné module: a family of linear maps on the
primitive Witt vectors of the various lengths, compatible with the Verschiebung, induces a linear
map on the colimit. -/
def lift (g : ∀ n, primitiveSubmodule p n k H →ₗ[DieudonneRing p k] M)
    (hg : ∀ n, g (n + 1) ∘ₗ primitiveVerschiebung p n k H = g n) :
    UnipotentDieudonneModule p k H →ₗ[DieudonneRing p k] M :=
  Module.DirectLimit.lift _ _ _ _ g fun _ _ h x ↦
    LinearMap.apply_natLERec_eq _ (fun n ↦ g n) (fun n ↦ LinearMap.congr_fun (hg n)) h x

@[simp]
theorem lift_of (g : ∀ n, primitiveSubmodule p n k H →ₗ[DieudonneRing p k] M)
    (hg : ∀ n, g (n + 1) ∘ₗ primitiveVerschiebung p n k H = g n)
    (x : primitiveSubmodule p n k H) : lift g hg (of p n k H x) = g n x :=
  Module.DirectLimit.lift_of (G := fun n ↦ primitiveSubmodule p n k H) _ _ x

end Lift

/-! ### The kernel of the powers of `V` -/

variable (p k H) in
/-- The submodules of classes of primitive Witt vectors of length `n` increase with `n`. -/
theorem monotone_range_of : Monotone fun n ↦ LinearMap.range (of p n k H) :=
  monotone_nat_of_le_succ fun n ↦ by
    rintro _ ⟨x, rfl⟩
    exact ⟨primitiveVerschiebung p n k H x, of_primitiveVerschiebung x⟩

/-- **The kernel of `Vⁿ` on the unipotent Dieudonné module is the group of primitive Witt vectors
of length `n`**, that is, `Hom(G, W_n)`. -/
theorem V_pow_smul_eq_zero_iff {z : UnipotentDieudonneModule p k H} :
    DieudonneRing.V p k ^ n • z = 0 ↔ z ∈ LinearMap.range (of p n k H) := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨m, x, rfl⟩ := exists_of z
    rw [← map_smul, map_eq_zero_iff _ of_injective] at hz
    induction m with
    | zero => exact monotone_range_of p k H n.zero_le ⟨x, rfl⟩
    | succ m ih =>
      rcases le_or_gt (m + 1) n with hn | hn
      · exact monotone_range_of p k H hn ⟨x, rfl⟩
      -- The zeroth coordinate of `x` is the `n`-th coordinate of `Vⁿ x = 0`, so `x` is a
      -- Verschiebung.
      have h₀ : (x : TruncatedWittVector p (m + 1) H).coeff 0 = 0 := by
        rw [← TruncatedWittVector.coeff_dieudonneRing_V_pow_smul_of_eq_add (k := k) (m := n)
          (x : TruncatedWittVector p (m + 1) H) (i := ⟨n, hn⟩) (by simp), ← Submodule.coe_smul,
          hz, Submodule.coe_zero, TruncatedWittVector.coeff_zero]
      obtain ⟨y, hy⟩ := TruncatedWittVector.coeff_zero_eq_zero_iff_exists_verschiebung.1 h₀
      have hx : x = primitiveVerschiebung p m k H ⟨y, by
          rw [mem_primitiveSubmodule, ← verschiebung_mem_primitive_iff, hy]
          exact mem_primitiveSubmodule.1 x.property⟩ :=
        Subtype.ext (by simp [hy])
      rw [hx, of_primitiveVerschiebung]
      refine ih _ (primitiveVerschiebung_injective ?_)
      rw [map_smul, ← hx, hz, map_zero]
  · rintro ⟨x, rfl⟩
    rw [← map_smul, map_eq_zero_iff _ of_injective]
    exact Subtype.ext (TruncatedWittVector.dieudonneRing_V_pow_smul_eq_zero le_rfl _)

/-- The generator `V` acts locally nilpotently on the unipotent Dieudonné module. -/
theorem exists_V_pow_smul_eq_zero (z : UnipotentDieudonneModule p k H) :
    ∃ n, DieudonneRing.V p k ^ n • z = 0 := by
  obtain ⟨n, x, rfl⟩ := exists_of z
  exact ⟨n, V_pow_smul_eq_zero_iff.2 ⟨x, rfl⟩⟩

variable (p) in
/-- The unipotent Dieudonné module vanishes exactly when there are no nonzero primitive elements,
that is, no nontrivial homomorphisms `G → 𝔾ₐ`. -/
theorem subsingleton_iff :
    Subsingleton (UnipotentDieudonneModule p k H) ↔
      ∀ a : H, Bialgebra.IsPrimitiveElem k a → a = 0 := by
  refine ⟨fun _ a ha ↦ ?_, fun h ↦ subsingleton_of_forall_eq 0 fun z ↦ ?_⟩
  · have hx : (TruncatedWittVector.oneEquiv p H).symm a ∈ primitiveSubmodule p 1 k H := by
      simpa using ha
    have h : (⟨_, hx⟩ : primitiveSubmodule p 1 k H) = 0 := of_injective (Subsingleton.elim _ _)
    simpa using congrArg Subtype.val h
  · obtain ⟨n, x, rfl⟩ := exists_of z
    have hx := mem_primitiveSubmodule.1 x.property
    rw [primitive_eq_bot h, AddSubgroup.mem_bot] at hx
    rw [(Submodule.coe_eq_zero (x := x)).1 hx, map_zero]

/-- The unipotent Dieudonné module of the monoid algebra of a commutative monoid `M` is zero. If `M`
is a commutative group, this says that **the unipotent Dieudonné module of the diagonalizable group
`D(M)` is zero**. -/
instance {M : Type*} [CommMonoid M] :
    Subsingleton (UnipotentDieudonneModule p k (MonoidAlgebra k M)) :=
  (subsingleton_iff p).2 fun _ ↦ MonoidAlgebra.isPrimitiveElem_iff.1

/-! ### Functoriality -/

variable (p) in
/-- A bialgebra homomorphism `H → K`, that is, a homomorphism `G' → G` of affine monoid schemes,
induces a map of unipotent Dieudonné modules. If `H` and `K` are Hopf algebras, `G' → G` is a
homomorphism of affine group schemes. -/
def map (f : H →ₐc[k] K) :
    UnipotentDieudonneModule p k H →ₗ[DieudonneRing p k] UnipotentDieudonneModule p k K :=
  Module.DirectLimit.map (G := fun n ↦ primitiveSubmodule p n k H)
    (G' := fun n ↦ primitiveSubmodule p n k K) (fun n ↦ primitiveMap n f) fun _ _ ↦
      LinearMap.comp_natLERec (fun n ↦ primitiveMap n f) fun _ ↦
        primitiveMap_comp_primitiveVerschiebung f

@[simp]
theorem map_of (f : H →ₐc[k] K) (x : primitiveSubmodule p n k H) :
    map p f (of p n k H x) = of p n k K (primitiveMap n f x) :=
  Module.DirectLimit.map_apply_of (G := fun n ↦ primitiveSubmodule p n k H)
    (G' := fun n ↦ primitiveSubmodule p n k K) _ _ x

@[simp]
theorem map_id : map p (BialgHom.id k H) = LinearMap.id := by
  simp only [map, primitiveMap_id]
  exact Module.DirectLimit.map_id (G := fun n ↦ primitiveSubmodule p n k H)

theorem map_comp {L : Type*} [CommRing L] [Bialgebra k L] (g : K →ₐc[k] L) (f : H →ₐc[k] K) :
    map p (g.comp f) = map p g ∘ₗ map p f := by
  simp only [map, primitiveMap_comp]
  exact (Module.DirectLimit.map_comp (G := fun n ↦ primitiveSubmodule p n k H)
    (G' := fun n ↦ primitiveSubmodule p n k K) (G'' := fun n ↦ primitiveSubmodule p n k L)
    _ _ _ _).symm

/-- The trivial homomorphism of affine monoid schemes induces zero. -/
@[simp]
theorem map_unitBialgHom_comp_counitBialgHom :
    map p ((Bialgebra.unitBialgHom k K).comp (Bialgebra.counitBialgHom k H)) = 0 := by
  ext n x
  simp

section Tensor

open _root_.TauCeti.Bialgebra.TensorProduct (projectLeft projectRight)

variable (p k H K) in
/-- **The unipotent Dieudonné module of a product** is the product of the unipotent Dieudonné
modules of the factors. The isomorphism is given by the restrictions to the two factors, that is,
by the projections of `H ⊗[k] K` to `H` and `K`. -/
def tensorEquiv : UnipotentDieudonneModule p k (H ⊗[k] K) ≃ₗ[DieudonneRing p k]
    UnipotentDieudonneModule p k H × UnipotentDieudonneModule p k K :=
  .ofLinearMap ((map p projectLeft).prod (map p projectRight))
    ((map p Bialgebra.TensorProduct.includeLeft).coprod
      (map p Bialgebra.TensorProduct.includeRight))
    (by
      simp only [LinearMap.prod_comp, LinearMap.comp_coprod, ← map_comp,
        Bialgebra.TensorProduct.projectLeft_comp_includeLeft,
        Bialgebra.TensorProduct.projectLeft_comp_includeRight,
        Bialgebra.TensorProduct.projectRight_comp_includeLeft,
        Bialgebra.TensorProduct.projectRight_comp_includeRight,
        map_unitBialgHom_comp_counitBialgHom, map_id]
      ext <;> simp)
    (by
      refine hom_ext fun n ↦ LinearMap.ext fun x ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.prod_apply, Function.prod_apply,
        LinearMap.coprod_apply, map_of, LinearMap.id_apply, ← map_add]
      refine congrArg _ (Subtype.ext ?_)
      simpa using
        map_includeLeft_add_map_includeRight_of_mem_primitive (mem_primitiveSubmodule.1 x.property))

@[simp]
theorem tensorEquiv_apply (z : UnipotentDieudonneModule p k (H ⊗[k] K)) :
    tensorEquiv p k H K z = (map p projectLeft z, map p projectRight z) :=
  (rfl)

@[simp]
theorem tensorEquiv_symm_apply
    (z : UnipotentDieudonneModule p k H × UnipotentDieudonneModule p k K) :
    (tensorEquiv p k H K).symm z =
      map p Bialgebra.TensorProduct.includeLeft z.1 +
        map p Bialgebra.TensorProduct.includeRight z.2 :=
  (rfl)

end Tensor

end UnipotentDieudonneModule

/-- The unipotent Dieudonné module as a functor from commutative Hopf algebras to modules over the
Dieudonné ring; it is contravariant in the affine group. -/
@[expose, simps obj]
def unipotentDieudonneFunctor : CommHopfAlgCat.{v} k ⥤ ModuleCat.{v} (DieudonneRing p k) where
  obj H := .of _ (UnipotentDieudonneModule p k H)
  map f := ModuleCat.ofHom (UnipotentDieudonneModule.map p f.hom)
  map_id _ := congrArg ModuleCat.ofHom UnipotentDieudonneModule.map_id
  map_comp f g := congrArg ModuleCat.ofHom (UnipotentDieudonneModule.map_comp g.hom f.hom)

@[simp]
theorem unipotentDieudonneFunctor_map {G G' : CommHopfAlgCat.{v} k} (f : G ⟶ G') :
    (unipotentDieudonneFunctor p k).map f =
      ModuleCat.ofHom (UnipotentDieudonneModule.map p f.hom) :=
  rfl

end TauCeti
